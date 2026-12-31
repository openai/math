module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stitch
import Mathlib.Tactic.Abel

/-!
# Echo moves

Transfer comparisons on pressure and ideal states through heating and
pressing. We cover

* ext-ext: arbitrary shear.
* int-int: shear, star formal and ideal (same additive function).
* ext-int: column feed, using a pressure to ideal probe.
* int-ext: row feed, again using a probe.

Estimates in the latter two cases are stated using feed between pressure
and ideal themselves; the implementation is by `Fog.through` using
the probe. The extra error in these cases is from approximate caps,
used to remove off-diagonal gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN port

variable {G : Geo finiteKit} {W I C : Type}
  [Finite W] [AddCommGroup W] [Finite I] [Finite C]

/-- Steering hypothesis local to one pair of raw inputs. -/
def Floats (s : I ↪ C) (u : ℝ) (d w : Fog G) (η : ℝ)
    (p : Node G (Pairline W I)) (x y : Node G (Ribbon W C)) :=
  Slides u d w η (once s p x) (once s p y)

variable {s : I ↪ C} {u η : ℝ} {d w : Fog G}
  {p : Node G (Pairline W I)} {x y : Node G (Ribbon W C)}
  {S T : Type}

namespace Floats

/-- External gate, cost on ideal only. -/
lemma shell (h : Floats s u d w η p x y) {l : S ↪ C} {r : T ↪ C}
    (hl : Apart s l) (hr : Apart s r) (a : Apart l r)
    (f : Ribbon W S → Ribbon W T) :
    w.trip (stitch a f) (echo s u p x) (echo s u p y) ≤ d.trip (stitch a f) x y + 2*η := by
  refine (Slides.trip h _ (.refl _) (.refl _)).trans_eq (congrArg (· + _) ?_)
  refine (d.trip_sq ((Equiv.refl _).prodCongr (stitch a f)) _ (echoMap s) (echoMap s)
    (tandem p x) (tandem p y) ?_).trans (d.trip_pad2 ..)
  rintro ⟨⟨z,b⟩,v⟩
  let i := ins r (f (see l v))
  have hi : see s i = 0 := apart_see_ins hr _
  change (patch s v z + ins r (f (see l (patch s v z))),b - see s v,see s v) =
    (patch s (v+i) z,b - see s (v+i),see s (v+i))
  rw [map_add,hi,add_zero,see_out hl]
  congr 1
  simpa [hi] using (patch_shift s v i z 0).symm

/-- Internal gate. -/
lemma core (h : Floats s u d w η p x y) {l : S ↪ I} {r : T ↪ I}
    (a : Apart l r)
    (f : Ribbon W S → Ribbon W T) (g : Ribbon W S →+ Ribbon W T) :
    w.trip (stitch (apart_trans s a) f) (echo s u p x) (echo s u p y) ≤
      d.shakes p ((stitch a f).prodCongr (stitch a g)) +
      d.trip (stitch (apart_trans s a) g) x y + 2*η := by
  let U := stitch (apart_trans s a) f
  let V := stitch (apart_trans s a) g
  let P := (stitch a f).prodCongr (stitch a g)
  let L := stitch a g
  refine (Slides.trip h U L L).trans (add_le_add ?_ le_rfl)
  have square : ∀ j, (U.prodCongr (L.prodCongr L)) (echoMap s j) =
      echoMap s ((P.prodCongr V) j) := by
    rintro ⟨⟨z,b⟩,v⟩
    let i := ins r (f (see l z))
    let k := ins r (g (see l (see s v)))
    have ev : V v = v + ins s k := by
      rw [stitch_apply,ins_trans]; rfl
    have ek : L (b - see s v) = L b - (see s v + k) := by
      rw [stitch_apply,map_sub,map_sub,map_sub]
      exact (add_sub_add_comm b _ _ k).symm
    change (U (patch s v z), L (b - see s v), L (see s v)) =
      (patch s (V v) (z+i), L b - see s (V v), see s (V v))
    rw [ev,ek,map_add,see_ins]
    congr 1
    rw [stitch_apply,ins_trans,see_trans,see_patch,patch_shift,see_ins,map_sub]
    change _ + ins s i = _
    abel
  refine le_trans (le_of_eq (d.trip_sq _ _ _ _ _ _ square)) ?_
  have t := d.trip_trans (P.prodCongr (.refl _)) ((Equiv.refl _).prodCongr V)
    (tandem p x) (tandem p x) (tandem p y)
  rw [d.trip_pad, d.trip_pad2] at t
  exact t

private lemma splice (h : Floats s u d w η p x y)
    (U V : Equiv.Perm (Ribbon W C)) (P : Equiv.Perm (Pairline W I × Ribbon W C))
    (c : Equiv.Perm (Ribbon W C × Pairline W I)) (t : ℝ)
    (hc : sendBy c (toast G (Ribbon W C) (Ribbon W I) (Ribbon W I) u) = toast G _ _ _ u ∧
      (clearFog G).shakes (coneAdd (once s p y) (toast G _ _ _ u)) c ≤ t)
    (hs : ∀ z, c ((U.prodCongr (.refl _)) (echoMap s z)) =
      echoMap s (((Equiv.refl _).prodCongr V) (P z))) :
    w.trip U (echo s u p x) (echo s u p y) ≤
      d.shakes (tandem p x) P + d.trip V x y + t + 2*η := by
  refine (Slides.trip_spiced h U (.refl _) (.refl _) c _ hc).trans ?_
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  refine le_trans (le_of_eq (d.trip_sq (P.trans ((Equiv.refl _).prodCongr V))
    _ (echoMap s) (echoMap s) (tandem p x) (tandem p y) hs)) ?_
  refine (d.trip_trans _ _ _ (tandem p x) _).trans_eq ?_
  rw [d.trip_pad2]

variable [IsCone G] {t : ℝ}
omit [Finite I] [Finite C] in
lemma outer_right {s : I ↪ C} {l : S ↪ C} {r : T ↪ I} (hl : Apart s l) :
    Apart l (r.trans s) := fun i _ => (hl _ i).symm

/-- External column. -/
lemma column (h : Floats s u d w η p x y) (hu : 0 ≤ u) (hy : Bracket (once s p y) u t)
    {l : S ↪ C} (r : T ↪ I) (hl : Apart s l)
    (f : Ribbon W S → Ribbon W T) (g : Ribbon W S →+ Ribbon W T) :
    w.trip (stitch (outer_right (r := r) hl) f) (echo s u p x) (echo s u p y) ≤
      d.feed x p (fun v => (ins r (f (see l v)), ins r (g (see l v)))) +
      d.trip (stitch (outer_right (r := r) hl) g) x y + 4*t + 2*η := by
  let j v := ins r (f (see l v))
  let k := (ins r).comp (g.comp (see l))
  let U := stitch (outer_right (r := r) hl) f
  let V := stitch (outer_right (r := r) hl) g
  let c := lowerWire (fun v => ((0 : Ribbon W I), k v))
  let P := upperWire (fun v => (j v, k v))
  rw [← d.shakes_upper]
  refine h.splice U V P c _ (starch_in hu hy c k (fun _ =>
    Prod.ext rfl (Prod.ext (add_zero _) rfl))) ?_
  rintro ⟨⟨z,b⟩,v⟩
  let m := patch s v z
  have hm : U m = m + ins s (j v) := by
    rw [stitch_apply,show see l m = see l v from see_out hl v z,ins_trans]
  have km : k (U m) = k v := by
    have : see l (U m) = see l v := by
      rw [hm,map_add,apart_see_ins hl.symm,add_zero]
      exact see_out hl v z
    exact congrArg (fun a => ins r (g a)) this
  have ev : V v = v + ins s (k v) := by rw [stitch_apply,ins_trans]; rfl
  change (U m,b - see s v + 0,see s v + k (U m)) =
    (patch s (V v) (z+j v), b+k v - see s (V v), see s (V v))
  rw [km,hm,ev,map_add,see_ins,add_sub_add_right_eq_sub,add_zero,
    patch_shift,see_ins,map_sub]
  congr 1
  change _ = m + _ + _
  abel

/-- External row. -/
lemma row (h : Floats s u d w η p x y) (hu : 0 ≤ u) (hy : Bracket (once s p y) u t)
    (l : S ↪ I) {r : T ↪ C} (hr : Apart s r)
    (f : Ribbon W S → Ribbon W T) (g : Ribbon W S →+ Ribbon W T) :
    w.trip (stitch (outer_right (r := l) hr).symm f) (echo s u p x) (echo s u p y) ≤
      d.feed p x (fun z => ins r (f (see l z.1) - g (see l z.2))) +
      d.trip (stitch (outer_right (r := l) hr).symm g) x y + 4*t + 2*η := by
  let U := stitch (outer_right (r := l) hr).symm f
  let V := stitch (outer_right (r := l) hr).symm g
  let j z := ins r (f (see l z))
  let k := (ins r).comp (g.comp (see l))
  let c := upperWire (fun a : Pairline W I => - k a.1)
  let P := lowerWire (fun z : Pairline W I => ins r (f (see l z.1) - g (see l z.2)))
  refine h.splice U V P c _ (starch_out hu hy c (-k) (fun _ => rfl)) ?_
  rintro ⟨⟨z,b⟩,v⟩
  let v' := v + ins r (f (see l z) - g (see l b))
  let m := patch s v z
  have h' : see s v' = see s v := by
    rw [show v' = v + _ from rfl,map_add,apart_see_ins hr,add_zero]
  have em : U m = m + j z := by
    rw [stitch_apply,see_trans,show see s m = z from see_patch s v z]
  have ev : V v' = v' + k (see s v) := by rw [stitch_apply,see_trans,h']; rfl
  have ed : see s (V v') = see s v := by
    rw [stitch_apply,map_add,apart_see_ins hr,add_zero,h']
  change (U m + -k (b - see s v), b - see s v, see s v) =
    (patch s (V v') z,b - see s (V v'),see s (V v'))
  rw [ed,em]
  congr 1
  rw [patch_eq,ed,ev,map_sub,show m = _ from patch_eq s v z]
  have e' : v' = v + (j z - k b) := congrArg (v + ·) (map_sub (ins r) _ _)
  rw [e']
  abel

end Floats

end OAI.NumberTheory.Langlands.BlochKato.Cal

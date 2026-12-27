module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Manifest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpMatch

/-!
# Payloads for arch-only morphisms

`Frosting`: realizes a target matrix profile on a root pin, working
the pin gate (and thus on the slot also cut by spokes).
Corresponding Sat arrows are compatible between durations.
Also along window steps.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
open P2 SharedCat Ribbon _root_.CategoryTheory CategoryTheory

variable {C : Context} {W V : WX C}
variable {p : W.Pose} {X : W.α → Ribbon}
variable {x y : W.α → Wrd Unit}
variable (tx : p.Lays (fun i => (X i).tag (x i)))
variable (ty : p.Lays (fun i => (X i).tag (y i)))

/-- Write exact box endpoints for unary tagged roots in terms of face. -/
noncomputable abbrev cake (k l : W.Depth) (y : W.α → Wrd Unit) : W.Box :=
  ⟨⟨p.face y,tx.frost W.north (l-k)⟩,tx.top (W.north.single (-k))⟩

/-- Section formula between cake boxes. -/
noncomputable abbrev iceCake (k l) (f : p.FaceOp x y) :
    (tx.cake k l x).sec ⟶ (tx.cake k l y).sec :=
  (W.realize (tx.frost W.north (l-k)) 0 f).Γ.app
    (tx.top (W.north.single (-k))) (tx.top (W.north.single (-k))) (add_zero _).le

structure Frosting (_tx : p.Lays (fun i => (X i).tag (x i)))
    (_ty : p.Lays (fun i => (X i).tag (y i)))
    (φ : ∀ i, Signal ((X i).tag (x i)) ((X i).tag (y i)))
    (t : W.Depth) (f : p.FaceOp x y) : Prop where
  works : W.station.Works (.arch p.root (W.span t)) 0 f
  mat : ∀ i ℓ g, (f i).mat ℓ (g ∘ W.k i) =
    (normalize ((X i).tag (x i)) ((X i).tag (y i))).symm (φ i) ℓ g

variable {tx ty}
variable {φ : ∀ i, Signal ((X i).tag (x i)) ((X i).tag (y i))}
variable {t u : W.Depth} {f g : p.FaceOp x y}

namespace Frosting
variable (h : tx.Frosting ty φ t f)
include h

lemma pin : W.station.Has [W.pin p.root W.north t] 0 f := by
  rw [← W.span_cuts]; exact h.works.has

lemma has : W.station.Has (tx.frost W.north t) 0 f :=
  tx.frost_has h.pin

private lemma eval_eq_gate (k : tx.Frosting ty φ u g)
    (hf : W.station.Has ((Gate.arch p.root (W.span u)).cuts W.dial) 0 f) :
    W.station.eval ((Gate.arch p.root (W.span u)).cuts W.dial) 0 f =
      W.station.eval ((Gate.arch p.root (W.span u)).cuts W.dial) 0 g := by
  refine Station.ext_shows hf.src hf.tgt fun s => ?_
  have fit : ((Gate.arch p.root (W.span u)).key s.i).zone.Fits
      ((Gate.arch p.root (W.span t)).key s.i) :=
    (WZone.fits_withPin ((W.span t).atIndex s.i)).mpr (WZone.fits_zone _)
  refine (hf.shows s ((h.works.single s.i).fits fit)).compared
    (k.works.shows s) (s.accurate_gate _ k.works.wf) ?_
  intro l _
  obtain ⟨_,rfl⟩ := (W.k s.i).injective.surjective_comp_right l
  rw [WOp.testMat,WOp.testMat,h.mat,k.mat]

private lemma eval_eq_pin (k : tx.Frosting ty φ u g)
    (hf : W.station.Has [W.pin p.root W.north u] 0 f) :
    W.realize [W.pin p.root W.north u] 0 f =
      W.realize [W.pin p.root W.north u] 0 g := by
  rw [← W.span_cuts] at hf ⊢
  exact h.eval_eq_gate k hf

private lemma eval_eq_short (k : tx.Frosting ty φ u g) (le : u ≤ t) :
    W.station.eval (tx.frost W.north u) 0 f =
      W.station.eval (tx.frost W.north u) 0 g := by
  have pin : W.station.Has [W.pin p.root W.north u] 0 f := by
    refine h.pin.res k.pin.src k.pin.tgt (W.station.restr_of_le ?_)
    intro _ m
    cases List.mem_singleton.mp m
    exact ⟨_,List.mem_cons_self,W.pin_mono _ _ le⟩
  have r := W.station.restr (tx.pin_sub_frost W.north u)
  rw [← pin.eval_descend k.has.src k.has.tgt r,
    ← k.pin.eval_descend k.has.src k.has.tgt r]
  rw [show W.station.eval _ _ _ = _ from h.eval_eq_pin k pin]

lemma descends (k : tx.Frosting ty φ u g) (le : u ≤ t) :
    ∃ a b,
      (W.realize (tx.frost W.north t) 0 f).descend a b =
        W.realize (tx.frost W.north u) 0 g := by
  have r : W.station.Restr (tx.frost W.north t) (tx.frost W.north u) :=
    W.station.restr_of_le fun _ m => by
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,W.pin_mono _ _ le⟩
      · exact ⟨_,List.mem_cons_of_mem _ m,le_rfl⟩
  exact ⟨_,_, (h.has.eval_descend k.has.src k.has.tgt r).trans (h.eval_eq_short k le)⟩

omit h

lemma square_res {x y : W.α → Wrd W.I} {ps qs a b}
    (i : Box.Sends (W := W) ⟨⟨x,ps⟩,a⟩ ⟨⟨x,qs⟩,b⟩)
    (j : Box.Sends (W := W) ⟨⟨y,ps⟩,a⟩ ⟨⟨y,qs⟩,b⟩)
    (f : Sat (W.limb x ps) (W.limb y ps) 0)
    (g : Sat (W.limb x qs) (W.limb y qs) 0)
    (d : ∃ r s, f.descend r s = g) (k l) :
    i.hom ≫ g.Γ.app b b l = f.Γ.app a a k ≫ j.hom := by
  obtain ⟨r,s,rfl⟩ := d
  have e : i.chart ≫ (f.descend r s).app b b l = f.app a a k ≫ j.chart := by
    rw [i.chart_eq_res r,j.chart_eq_res s, ← Category.assoc (f.app ..),
      ← f.res_descend r s, Category.assoc, Category.assoc,
      Sat.pre, Sat.post]
  have := congrArg (sections W.I _).map e
  rw [Functor.map_comp,Functor.map_comp] at this
  exact this

variable {k l k' l' : W.Depth}

attribute [local irreducible] Γ Γmap

lemma square (h : tx.Frosting ty φ (l-k) f) (j : tx.Frosting ty φ (l'-k') g)
    (le : l'-k' ≤ l-k)
    (u : (tx.cake k l x).Sends (tx.cake k' l' x))
    (v : (tx.cake k l y).Sends (tx.cake k' l' y)) :
    u.hom ≫ tx.iceCake k' l' g = tx.iceCake k l f ≫ v.hom :=
  square_res u v _ _ (h.descends j le) (add_zero _).le (add_zero _).le

variable {s : W.Step V} [Nonempty V.α] {p' : V.Pose}
variable {tx' : p'.Lays (fun j => (X (s.r j)).tag (x (s.r j)))}
variable {ty' : p'.Lays (fun j => (X (s.r j)).tag (y (s.r j)))}
variable {t' : V.Depth} {f' : p'.FaceOp (x ∘ s.r) (y ∘ s.r)}

include h in
private lemma matches_step (h' : tx'.Frosting ty' (fun j => φ (s.r j)) t' f')
    (e : ∀ j, t (s.r j) = t' j) :
    s.Matches (tx.frost W.north t) (tx'.frost V.north t') f f' := by
  refine (Step.Matches.of_works h.works h'.works ?_ ?_).restrict ?_ ?_
  · intro i
    simp [Gate.key,WKey.reaxis,tx.step_root s tx']
    ext
    change max (t _) 0 = max (t' _) 0
    rw [e]
  · intro i ℓ g _
    obtain ⟨a,rfl⟩ := (V.k i).injective.surjective_comp_right g
    have r : (a ∘ V.k i) ∘ s.e = a ∘ W.k (s.r i) := by ext; simp
    rw [r,h.mat,h'.mat]
  · rw [W.span_cuts]; exact W.station.restr (tx.pin_sub_frost ..)
  · rw [V.span_cuts]; exact V.station.restr (tx'.pin_sub_frost ..)

lemma send_step [Subsingleton V.α] {m n : V.Depth} {j : V.α} {A B : Dress C}
    (h : tx.Frosting ty φ (l-k) f)
    (h' : tx'.Frosting ty' (fun i => φ (s.r i)) (n-m) f')
    (e : ∀ i, (l-k : W.Depth) (s.r i) = (n-m : V.Depth) i)
    (a : (tx.cake k l x).Sees (s.r j) A) (b : (tx.cake k l y).Sees (s.r j) B)
    (c : (tx'.cake m n (x ∘ s.r)).Sees j A) (d : (tx'.cake m n (y ∘ s.r)).Sees j B) :
    a.send b (tx.iceCake k l f) = c.send d (tx'.iceCake m n f') := by
  have u := s.matchBox_of_addr j (by infer_instance) (a.addr.trans c.addr.symm)
  have v := s.matchBox_of_addr j (by infer_instance) (b.addr.trans d.addr.symm)
  have r := (h.matches_step h' e).rel h.has h'.has u.toMatchTray v.toMatchTray (by simp)
  exact Box.SeesG.send_step s a b c d u v
    (r.comm_skip u.d v.d (add_zero _).le (add_zero _).le)

end Frosting

open WireBox.Records

noncomputable section
variable (tx ty)

abbrev cakeSee (k l i) :
    (tx.cake k l y).Sees i (((X i).tag (y i)).wire C |>.dressB (.infinite ratInf) (k i) (l i)) :=
  (ty.records.capturesB W.north k l).sees i

abbrev cakeSend (k l : W.Depth) (i) (f : p.FaceOp x y) :
    (((X i).tag (x i)).arch C).B (k i) (l i) ⟶
      (((X i).tag (y i)).arch C).B (k i) (l i) :=
  (tx.cakeSee tx k l i).send (tx.cakeSee ty k l i) (tx.iceCake k l f)

variable {k l k' l' : W.Depth}

include ty in
lemma cake_move (hk : k' ≤ k) (hl : l' ≤ l) :
    (tx.cake k l y).Refines (tx.cake k' l' y) :=
  ty.wireBox.refinesB W.north hk hl

lemma cake_tr (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    (tx.cakeSee ty k l i).send (tx.cakeSee ty k' l' i) (tx.cake_move ty hk hl).hom =
      (((X i).tag (y i)).arch C).tr (hk i) (hl i) :=
  ty.records.lifts_tr W.north hk hl i

attribute [local instance_reducible] Matrix.map Matrix.of Equiv.refl
variable {tx ty}

lemma Frosting.cake_square (h : tx.Frosting ty φ (l-k) f) (j : tx.Frosting ty φ (l'-k') g)
    (hk : k' ≤ k) (hl : l' ≤ l) (le : l'-k' ≤ l-k) (i) :
    (((X i).tag (x i)).arch C).tr (hk i) (hl i) ≫ tx.cakeSend ty k' l' i g =
      tx.cakeSend ty k l i f ≫ (((X i).tag (y i)).arch C).tr (hk i) (hl i) := by
  rw [← cake_tr tx tx hk hl, ← cake_tr tx ty hk hl]
  unfold cakeSend
  rw [← Box.SeesG.send_comp, ← Box.SeesG.send_comp, h.square j le]

variable (tx ty)

/-- Formula for this one slice of cake. -/
structure Slice (k l : W.Depth) (f : p.FaceOp x y) (i : W.α)
    (m : Pen C ((X i).tag (x i)) ((X i).tag (y i))) : Prop where
  fits : m.Fits 1
  send : tx.cakeSend ty k l i f = m.app (fits.refl (k i)) (fits.refl (l i))

variable {tx ty}
variable {m : ∀ i, Pen C ((X i).tag (x i)) ((X i).tag (y i))}

attribute [local irreducible] Γ Γmap

lemma Slice.onB (h : ∀ i, tx.Slice ty k l f i (m i)) :
    tx.ScribeB ty W.north k l k l m (tx.frostB ty W.north k l f) :=
  ⟨fun i => (h i).fits.refl _, fun i => (h i).fits.refl _, fun i => (h i).send⟩

variable {a b : W.Cap}

lemma onR_frost_iff {ha : W.north.get a = -k} {hb : W.north.get b = -k} (le : a ≤ b) :
    tx.OnR ty W.north l l ha ha m (tx.frostR ty W.north a (l-k) f) ↔
      tx.OnR ty W.north l l hb hb m (tx.frostR ty W.north b (l-k) f) := by
  refine onR_increase le le ?_
  let F := (tx.frostSat ty W.north (l-k) f).Γ
  exact (F.post (tx.same_top ty _) (homOfLE (ty.top_mono le))).trans
    (F.pre (homOfLE (tx.top_mono le)) (tx.same_top ty _)).symm

lemma Slice.onR (ha : W.north.get a = -k) (h : ∀ i, tx.Slice ty k l f i (m i)) :
    tx.OnR ty W.north l l ha ha m (tx.frostR ty W.north a (l-k) f) := by
  have e : W.north.get (a ⊔ W.north.single (-k)) = -k := by simp [ha]
  exact (onR_frost_iff (hb := e) le_sup_left).mpr
    ((onR_frost_iff le_sup_right).mp (onR_single_iff.mpr (Slice.onB h)))

section
variable [Nonempty V.α]
variable {i : W.α} {j : V.α} {p' : V.Pose}
variable {tx' : p'.Lays (fun _ => (X i).tag (x i))}
variable {ty' : p'.Lays (fun _ => (X i).tag (y i))}
variable {f' : p'.FaceOp (fun _ => x i) (fun _ => y i)}

lemma Frosting.reflect (h : tx.Frosting ty φ (l-k) f)
    (e : V.Extends j W i)
    (h' : tx'.Frosting ty' (fun _ => φ i)
      (Ctrl.const _ (l i) - Ctrl.const _ (k i)) f')
    {n} (s : tx'.Slice ty' (Ctrl.const _ (k i)) (Ctrl.const _ (l i)) f' j n) :
    tx.Slice ty k l f i n := by
  have := e.covers.one
  refine ⟨s.fits, ?_⟩
  exact (h.send_step (s := e.step) h' (fun _ => rfl)
      (tx.cakeSee tx k l i) (tx.cakeSee ty k l i)
      (tx'.cakeSee tx' _ _ j) (tx'.cakeSee ty' _ _ j)).trans s.send

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

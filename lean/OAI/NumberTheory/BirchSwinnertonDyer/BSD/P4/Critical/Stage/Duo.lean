module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage.Root
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingTail

/-!
# A second seam, and its tail

Keep the first leaf at critical width zero (its spoke subtracted).
Add second leaf seams of either sign. Root-band vanishing persists.
Indeed in the presence of the root marker, pinning the second leaf
(at a spare place) gives vanishing by clearing these seams and tuning
width to use the one-leaf case. Hence one can tune the second width
to zero and use two-critical vanishing.

Consequently root guards for the second leaf now give direct vanishing.
Including the case of disjoint compact seams. To extend this case to
a compact/capped pair, we truncate. Indeed pinning with a tiny
duration gives vanishing (clear seams and use tiny rectangles); using
this, imposing a seam of tiny mass gives vanishing too.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage

open _root_.CategoryTheory CategoryTheory P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound WX

variable {C : Context} {W : WX C} {S : Stage W} (m : W.Mist)

/-- Two leaves of the stage. -/
structure Duo (S : Stage W) where
  i : W.I
  j : W.I
  hi : i ∈ S.l
  hj : j ∈ S.l
  ne : i ≠ j

namespace Duo

variable (D : Duo S)

lemma ir : D.i ≠ S.r := S.nr D.hi
lemma jr : D.j ≠ S.r := S.nr D.hj

abbrev blade := S.blade D.j
abbrev first := S.cut D.i


/-- Error twists: the i spoke subtracted at critical width, with
signed capped seams on j and unrestricted widths at root and j. -/
inductive At : W.T → Prop
| start {d : W.T} (hd : Flat (d + D.first.val))
    (hw : ∀ k, k ≠ D.j → k ≠ S.r → width (d + D.first.val) k = width S.base k) :
    At d
| plus {d} {s : Cut W.S} (h : At d) (hs : s.val.Capped) : At (d + (D.blade s).val)
| minus {d} {s : Cut W.S} (h : At d) (hs : s.val.Capped) : At (d - (D.blade s).val)

variable {d e : W.T}

lemma base : D.At (S.base - D.first.val) := by
  apply At.start
  · rw [sub_add_cancel]
    exact S.flat_base
  · simp

lemma width_j (d : W.T) : width (d + D.first.val) D.j = width d D.j := by
  rw [width_add,S.width_cut_out D.ne.symm D.jr,add_zero]

variable {D} {s : Cut W.S}

namespace At

lemma star (h : D.At d) : S.Star d := by
  induction h with
  | @start d hd =>
    exact (add_sub_cancel_right d D.first.val) ▸
      ((S.star_flat hd).sub (S.star_cut _))
  | plus _ _ ih => exact ih.add (S.star_blade ..)
  | minus _ _ ih => exact ih.sub (S.star_blade ..)

lemma face (h : D.At d) {k} (kj : k ≠ D.j) (kr : k ≠ S.r) :
    width (d + D.first.val) k = width S.base k := by
  induction h with
  | start _ hw => exact hw k kj kr
  | plus _ _ ih => rwa [add_right_comm,width_add,S.width_blade_off kj kr,add_zero]
  | minus _ _ ih => rwa [sub_add_eq_add_sub,width_sub,S.width_blade_off kj kr,sub_zero]

lemma zero (h : D.At d) : width d D.i = 0 := by
  have w := h.face D.ne D.ir
  rwa [width_add,S.width_cut D.hi,S.base_leaf D.hi,add_eq_right] at w

lemma pos (h : D.At d) (w : 0 ≤ width d D.j) (k) (kr : k ≠ S.r) : 0 ≤ width d k := by
  by_cases kj : k = D.j
  · exact kj ▸ w
  by_cases ki : k = D.i
  · rw [ki,h.zero]
  have e := h.face kj kr
  rw [width_add,S.width_cut_out ki kr,add_zero] at e
  exact e.ge.trans' (S.base_nonneg kr)

lemma shift (h : D.At d) (he : Flat e)
    (w : ∀ k, k ≠ D.j → k ≠ S.r → width e k = 0) :
    D.At (d + e) := by
  induction h with
  | start hd hw =>
    exact .start (by rw [add_right_comm]; exact hd.add he)
      (fun k kj kr => by rw [add_right_comm,width_add,w k kj kr,add_zero,hw k kj kr])
  | plus _ hs ih => rw [add_right_comm]; exact ih.plus hs
  | minus _ hs ih => rw [sub_add_eq_add_sub]; exact ih.minus hs

lemma tune (h : D.At d) {k} (hk : k = D.j ∨ k = S.r) (t : Tune k d e) :
    D.At e := by
  have w (a) (aj : a ≠ D.j) (ar : a ≠ S.r) : width (e - d) a = 0 := by
    rw [width_sub,t.off (hk.elim (fun r => r ▸ aj) (fun r => r ▸ ar)),sub_self]
  exact add_sub_cancel d e ▸ h.shift (by simp [Flat,t.leg,t.seam]) w

lemma root (h : D.At d) : Tune S.r d e → D.At e := h.tune (.inr rfl)


lemma second (h : D.At d) : Tune D.j d e → D.At e := h.tune (.inl rfl)

lemma stalled (h : D.At d) (hd : Flat (d + D.first.val)) (w : 0 ≤ width d D.j) :
    S.Stalled D.i d :=
  ⟨D.hi, hd,h.zero,h.pos w⟩

lemma two (h : D.At d) (w : width d D.j = 0) : Vanish (S.fog m) [] d :=
  (h.star.two D.ir D.jr D.ne h.zero w (h.pos w.ge)).post _


/-- Vanishing after clearing j seams and tuning j. -/
private lemma peel (h : D.At d) (x : W.Depth)
    {ps : List (Cut W.T)} {p : Cut W.P} (hp : peg D.j p ∈ ps)
    (blade : ∀ e, D.At e → ∀ s : Cut W.S, s.val.Capped →
      Vanish (S.fog m) (D.blade s :: ps) e)
    (clear : ∀ e, D.At e → Flat (e + D.first.val) → width e D.j = x →
      Vanish (S.fog m) ps e) :
    Vanish (S.fog m) ps d := by
  induction h with
  | @start d hd hw =>
    obtain ⟨e,t,w,r⟩ := S.free_mark m (d:=d) hp x
    exact Vanish.of_rel r.symm
      (clear e ((At.start hd hw).second t) ((t.add_right _).flat hd) w)
  | plus h hs ih =>
    exact Vanish.of_rel ((blade _ (h.plus hs) _ hs).rel rfl) ih
  | minus h hs ih =>
    exact (blade _ h _ hs).back (sub_add_cancel ..).symm ih

variable {p : Cut W.P} {v : W.Plc}


private lemma double (h : D.At d) (f : Fresh p v) (u : Cut W.Depth) :
    Vanish (S.fog m) [peg D.j (nail v u),S.band p] d := by
  refine h.peel m u.val List.mem_cons_self (fun _ _ s hs => S.incident m D.jr hs f _) ?_
  intro e he hd w
  refine ((he.stalled hd (w.ge.trans' u.2)).vanish m p).cons ?_
  let t := Tune.sub_peg (d:=e) (i:=D.j) (nail v u)
  apply Stalled.vanish (i:=D.i)
  exact (he.second t).stalled ((t.add_right _).flat hd)
    (by rw [width_sub,width_peg,mass_nail,w,sub_self])

/-- Root vanishing even with second seam. -/
theorem band (h : D.At d) (p : Cut W.P) :
    Vanish (S.fog m) [S.band p] d := by
  obtain ⟨v,f⟩ := fresh p
  obtain ⟨e,t,w,r⟩ := S.free_of_vanish m v (d:=d) (i:=D.j) (ps:=[S.band p])
    (fun _ _ g => (h.second g).double m f _) 0
  refine Vanish.of_rel r.symm (((h.second t).two m w).cons ?_)
  let e' := Tune.sub_peg (d:=e) (i:=S.r) p
  exact ((h.second t).root e').two m ((e'.off D.jr).trans w)

/-- Free tuning at root for unmarked slots. -/
lemma free_root (h : D.At d) : S.Free m S.r [] d :=
  S.free_of_vanish m (.const _ Place.two) (fun _ _ t => (h.root t).band m _)


lemma blade_band (h : D.At d) (hs : s.val.Capped) (p : Cut W.P) :
    Vanish (S.fog m) [D.blade s,S.band p] d :=
  (h.band m p).cons ((h.minus hs).band m p)


lemma peg_band (h : D.At d) (p q : Cut W.P) :
    Vanish (S.fog m) [peg D.j p,S.band q] d :=
  (h.band m q).cons ((h.second (Tune.sub_peg p)).band m q)

/-- Kill by a root guard. -/
private lemma guarded (h : D.At d) (hs : s.val.Capped)
    {z : Cut W.T} (hz : ∀ {e}, D.At e → D.At (e - z.val))
    (g : ∃ p, IsGuard (S.fog m) [D.blade s,z] (S.band p)) :
    Vanish (S.fog m) [D.blade s,z] d := by
  obtain ⟨p,g⟩ := g
  have e := h.root (Tune.add_peg p)
  exact Vanish.guard g
    ((e.blade_band m hs p).swap.cons (hz e |>.blade_band m hs p).swap
      |>.perm (List.perm_append_comm (l₁:=[_]) (l₂:=[_,_])))

lemma blade_nail (h : D.At d) (hs : s.val.Capped) (v) (t : Cut W.Depth) :
    Vanish (S.fog m) [D.blade s,peg D.j (nail v t)] d :=
  h.guarded m hs (fun e => e.second (Tune.sub_peg _)) (S.pin_guard m D.jr hs v t)

lemma clash (h : D.At d) {t : Cut W.S} (hs : edge s.val) (ht : edge t.val)
    (ha : apart s.val t.val) :
    Vanish (S.fog m) [D.blade s,D.blade t] d :=
  h.guarded m (.of_edge hs) (fun e => e.minus (.of_edge ht)) (S.clash m D.jr hs ht ha)

lemma blade_free (h : D.At d) (hs : s.val.Capped) : S.Free m D.j [D.blade s] d :=
  S.free_of_vanish m (.const _ Place.two) (fun _ _ t => ((h.second t).blade_nail m hs _ _).swap)


end At

/-! ### Tail argument -/

private abbrev caps (S : Stage W) := Function.update (width S.base) S.r S.need
private abbrev δ (D : Duo S) := S.speck D.j (caps S)

namespace At

variable (A : Arch C)
include A

private lemma tiny_start (h : D.At d)
    (hd : Flat (d + D.first.val))
    (w : 0 ≤ width d D.j) (w' : width d D.j ≤ δ D) :
    Vanish (S.fog m) [] d := by
  obtain ⟨e,t,we,r⟩ := h.free_root m (S.need - width D.first.val S.r)
  apply Vanish.of_rel r.symm
  have he := h.root t
  have wr : width (e + D.first.val) S.r = S.need := by
    rw [width_add,we,sub_add_cancel]
  have wj := (D.width_j e).trans (t.off D.jr)
  have b : S.Thin (e + D.first.val) D.j (caps S) := by
    refine ⟨(t.add_right _).flat hd,wr.ge,?_,wj.le.trans w',?_⟩
    · intro k kr
      by_cases kj : k = D.j
      · rw [kj,wj]; exact w
      · rw [he.face kj kr]
        exact S.base_nonneg kr
    · intro k kj
      by_cases kr : k = S.r
      · rw [kr,wr,caps,Function.update_self]
      · rw [he.face kj kr,caps,Function.update_of_ne kr]
  have wi := (he.face D.ne D.ir).trans (S.base_leaf D.hi)
  exact (b.vanish_edge A m D.hi wi).back rfl (b.vanish m)


private lemma tiny_nail (h : D.At d) (v) {u : Cut W.Depth} (w : u.val ≤ δ D) :
    Vanish (S.fog m) [peg D.j (nail v u)] d := by
  refine h.peel m u.val List.mem_cons_self (fun _ e _ hs => e.blade_nail m hs _ _) ?_
  intro e he hd we
  refine (he.tiny_start m A hd (u.2.trans we.ge) (we.le.trans w)).cons ?_
  exact (he.second (Tune.sub_peg _)).two m
    (by rw [width_sub,width_peg,mass_nail,we,sub_self])

private lemma tiny_blade (h : D.At d) (hs : s.val.Capped)
    (w : mass s.val ≤ δ D) :
    Vanish (S.fog m) [D.blade s] d := by
  obtain ⟨e,t,we,r⟩ := h.blade_free m hs (mass s.val)
  have he := h.second t
  apply Vanish.of_rel r.symm
  apply Vanish.cons
  · let u : Cut W.Depth := ⟨mass s.val,map_nonneg _ s.2⟩
    apply Vanish.of_rel ((he.tiny_nail m A (.const _ Place.two) (u:=u) w).rel
      (sub_add_cancel ..).symm)
    exact (he.second (Tune.sub_peg _)).two m
      (by rw [width_sub,width_peg,mass_nail,we,show u.val = _ from rfl,sub_self])
  · exact (he.minus hs).two m (by rw [width_sub,S.width_blade D.jr,we,sub_self])


omit A in
private lemma split (D : Duo S) {t : Cut W.S} (hs : s.val.Capped)
    (ha : apart s.val t.val) :
    ∃ u v : Cut W.S,
      D.blade s = D.blade u + D.blade v ∧
      edge u.val ∧ apart u.val t.val ∧ v.val.Capped ∧ mass v.val ≤ δ D := by
  obtain ⟨T,ht,h⟩ := Seam.exists_tail_time (d:=δ D) s.val.controlled
    (S.speck_pos _ _) (S.speck_inv _ _)
  let u : Cut W.S := ⟨⟨_,s.val.controlled.cut T⟩,fun a => Seam.cut_nonneg (s.2 a) (T a)⟩
  have le : u.val ≤ s.val := fun a => Seam.cut_le (s.2 a) (T a)
  have sh : edge u.val := Seam.Short.cut _ ht
  let v : Cut W.S := ⟨s.val - u.val,sub_nonneg.mpr le⟩
  refine ⟨u,v,?_,sh,(fun a => Seam.apart_cut (ha a) (T a)),hs.sub (.of_edge sh),?_⟩
  · apply Subtype.ext
    change LegTwist.pair _ _ _ = LegTwist.pair _ _ _ + LegTwist.pair _ _ _
    rw [← map_add,show u.val+v.val = s.val from add_sub_cancel _ _]
  · intro a
    refine le_trans ?_ ((h a).2 _ le_rfl).nullUpper_mu
    exact mass.monotone' (Seam.le_nullUpper (v.val a))


/-- Disjoint capped × compact vanishing. -/
theorem apart_edge (h : D.At d) {t : Cut W.S} (hs : s.val.Capped) (ht : edge t.val)
    (ha : apart s.val t.val) :
    Vanish (S.fog m) [D.blade s,D.blade t] d := by
  obtain ⟨u,v,e,hu,ha,hv,w⟩ := split D hs ha
  rw [e]
  exact Vanish.add
    ((h.tiny_blade m A hv w).cons ((h.minus (.of_edge ht)).tiny_blade m A hv w)).swap
    ((h.minus hv).clash m hu ht ha)

end At
end Duo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage

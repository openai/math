module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond.Step.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Exp


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Depth P3.Stars P3.Vol Slice CategoryTheory

variable {ι : Type} {p : Aster ι Unit → Prop}

namespace Slice.Test

/-- A placement of dyadic coordinates on a spoke time. -/
structure Socket (a : Test p) where
  j : ι
  mem : j ∈ a.face
  frame : ClockFace
  fits : ∀ t ∈ a.times, t j - t a.center ∈ frame.frame
  lo : j = a.center → frame.lo = 0

namespace Socket

variable {a : Test p} (s : a.Socket)

def stripe (n : ℕ) : Set (ι → ℝ) :=
  {t | t s.j - t a.center ∈ s.frame.frame ∧
    s.frame.digit n (t s.j - t a.center) = true}

def slot {n : ℕ} (u : Fin n → Bool) : Set (ι → ℝ) :=
  {t | t s.j - t a.center ∈ s.frame.cell u}

lemma slot_sector {n : ℕ} (u : Fin n → Bool) : IsSector a.face (s.slot u) :=
  .Ico s.mem a.mem _ _

lemma stripe_sector (n : ℕ) : IsSector a.face (s.stripe n) := by
  classical
  have e : s.stripe n =
      ⋃ u : {u : Fin (n+1) → Bool // u (Fin.last n) = true}, s.slot u.1 := by
    ext t
    simp only [stripe,slot,_root_.Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists,
      exists_prop,ClockFace.digit_true_mem]
    simp only [and_comm]
  rw [e]
  exact .iUnion (fun u => s.slot_sector u.1)

lemma stripe_center (hj : s.j = a.center) (n : ℕ) : s.stripe n = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  have h := ht.2
  rw [hj, sub_self, ← s.lo hj, ClockFace.digit_lo] at h
  cases h

private lemma slot_succ {n : ℕ} (u : Fin (n+1) → Bool) :
    s.slot u = (if u (Fin.last n) then s.stripe n else (s.stripe n)ᶜ) ∩
      s.slot (fun i => u i.castSucc) := by
  ext t
  simp only [slot,_root_.Set.mem_ofPred_eq,Set.mem_inter_iff,ClockFace.mem_cell]
  rw [Fin.forall_fin_succ']
  cases u (Fin.last n) <;> simp [stripe] <;> tauto


lemma box_of_mem_slot {n : ℕ} {u : Fin n → Bool} {t : ι → ℝ} (h : t ∈ s.slot u) :
    t s.j - t a.center ∈ s.frame.box u := s.frame.cell_box _ h

def incl {q : Aster ι Unit → Prop} (g : p ≤ q) : (a.incl g).Socket :=
  ⟨s.j,s.mem,s.frame,s.fits,s.lo⟩

end Socket
end Slice.Test

variable [DecidableEq ι] {M : Type} {W : M → Window}
  {a b c : Test p}

namespace Pond

namespace Step

lemma advance_times (e : Step p W a b) {t} (ht : t ∈ b.times) :
    t a.center - t b.center ∈ Set.Icc e.lo e.hi := by
  apply e.mem_Icc
  by_cases h : a.center = b.center
  · simp [e.advances_same h,h]
  rw [e.advances_move h]
  exact (ht _ ⟨e.retained,h⟩).ne'

/-- Preferred frame for the step. -/
def socket (e : Step p W a b) : b.Socket where
  j := a.center
  mem := e.retained
  frame := .cover e.lo e.hi
  fits _ ht := ClockFace.subset_cover _ _ (e.advance_times ht)
  lo := e.lo_same

end Step

variable {C : Type*} [Category* C] [Preadditive C]

section

variable {X : Pond p W C}

/-- Binary tests. -/
def Laws.bits (L : X.Laws) (s : a.Socket) : Bit (X.obj a) where
  bit n := X.cut a (s.stripe n)
  idem _ := L.toLaws.cut_idem (s.stripe_sector _)
  commute _ _ := L.toLaws.cut_comm (s.stripe_sector _) (s.stripe_sector _)

lemma Laws.bits_cell (L : X.Laws) (s : a.Socket) {n : ℕ} (u : Fin n → Bool) :
    ((L.bits s).cell u).asHom = X.cut a (s.slot u) := by
  induction n with
  | zero =>
    have e : a.times ⊆ s.slot u := fun t ht => by
      change _ ∈ s.frame.cell _
      rw [ClockFace.cell_zero]; exact s.fits t ht
    rw [Bit.cell_zero, L.toLaws.cut_eq_id (s.slot_sector _) e]; rfl
  | succ n ih =>
    rw [Bit.cell_succ,s.slot_succ u]
    change ((L.bits s).digit n (u (Fin.last n))).asHom ≫
      ((L.bits s).cell _).asHom = _
    rw [ih]
    cases u (Fin.last n)
    · rw [_root_.ite_eq_right (by decide),L.cut_inter (s.stripe_sector _).compl (s.slot_sector _),
        L.cut_compl (s.stripe_sector _)]
      rfl
    · rw [_root_.ite_eq_left rfl,L.cut_inter (s.stripe_sector _) (s.slot_sector _)]
      rfl

lemma Laws.exists_time (L : X.Laws) {s} (hs : IsSector a.face s)
    (hne : X.cut a s ≠ 0) : ∃ t ∈ a.times, t ∈ s := by
  by_contra! h
  exact hne (L.support hs (Set.disjoint_left.mpr fun _ ht htime => h _ htime ht))

end

variable [CostCat C] {X Y : Pond p W (PropCat C)}

/-- Tame binary tests. -/
structure KeepsTime (X : Pond p W (PropCat C)) : Prop extends laws : X.Laws where
  tame {a : Test p} (s : a.Socket) : Clock.Tame (laws.bits s)

namespace KeepsTime

variable (h : X.KeepsTime)

/-- Time on the spoke. -/
def clock (s : a.Socket) : Clock (X.obj a) := ⟨s.frame,h.bits s,h.tame s⟩

lemma bits_bit (s : a.Socket) (n : ℕ) :
    ((h.clock s).bits.bit n).asHom = X.cut a (s.stripe n) := rfl

lemma cell (s : a.Socket) {n : ℕ} (u : Fin n → Bool) :
    (h.clock s).cell u = X.cut a (s.slot u) :=
  h.bits_cell s u

lemma sync (s t : a.Socket) : (h.clock s).Sync (h.clock t) :=
  fun _ _ => h.cut_comm (t.stripe_sector _) (s.stripe_sector _)

lemma touch (s : a.Socket) {l r : ℝ}
    (ht : ∀ t ∈ a.times, t s.j - t a.center ∈ Set.Icc l r) :
    (h.clock s).Touch l r := by
  intro _ u hu
  rw [cell] at hu
  obtain ⟨t,ht',hu'⟩ := h.exists_time (s.slot_sector _) hu
  exact ⟨_,s.box_of_mem_slot hu',ht t ht'⟩

lemma touch_step (e : Step p W a b) :
    (h.clock e.socket).Touch e.lo e.hi :=
  h.touch _ (fun _ => e.advance_times)

lemma carries (x : a.Socket) (f : a ≤ b) (y z : b.Socket)
    (hy : y.j = x.j) (hz : z.j = a.center) :
    (h.clock x).Carries (X.arr f) (h.clock y) (h.clock z) 0 := by
  intro _ _ _ r s t hn
  have hx := (x.slot_sector r).mono f.1
  rw [cell,cell,cell,h.cut_arr_assoc f (x.slot_sector _),
    ← h.cut_inter (y.slot_sector _) (z.slot_sector _),
    ← h.cut_inter hx ((y.slot_sector _).inter (z.slot_sector _))] at hn
  obtain ⟨v,_,h₁,h₂,h₃⟩ := h.exists_time (hx.inter ((y.slot_sector s).inter (z.slot_sector t)))
    (fun e => hn (by rw [e,Limits.comp_zero]))
  exact ⟨_, x.box_of_mem_slot h₁, _, y.box_of_mem_slot h₂, _, z.box_of_mem_slot h₃, by
    rw [hy,hz]; ring⟩

lemma tracks (m : M) {j r} (g : a.Cover b j r (W m))
    (x : b.Socket) (y : a.Socket) (hy : x.j = y.j) :
    (h.clock x).Tracks (X.remove m g) (h.clock y) := by
  intro _ _ s t hn
  have hs := (y.slot_sector t).mono g.restrict.sub
  rw [cell,cell,h.remove_cut m g (y.slot_sector _), ← Category.assoc,
    ← h.cut_inter (x.slot_sector _) hs] at hn
  obtain ⟨v,_,h₁,h₂⟩ := h.exists_time ((x.slot_sector s).inter hs)
    (fun e => hn (by rw [e,Limits.zero_comp]))
  exact ⟨_,x.box_of_mem_slot h₁,by rw [hy,g.center]; exact y.box_of_mem_slot h₂⟩

lemma tracks_self (x y : a.Socket) (hy : x.j = y.j) :
    (h.clock x).Tracks (𝟙 _) (h.clock y) := by
  intro _ _ s t hn
  rw [cell,cell,Category.id_comp, ← h.cut_inter (x.slot_sector _) (y.slot_sector _)] at hn
  obtain ⟨v,_,h₁,h₂⟩ := h.exists_time ((x.slot_sector s).inter (y.slot_sector t)) hn
  exact ⟨_,x.box_of_mem_slot h₁,by rw [hy]; exact y.box_of_mem_slot h₂⟩

include h

lemma relabel {N : Type} (s : N → M) : (X.relabel s).KeepsTime :=
  ⟨h.laws.relabel s, h.tame⟩

lemma restrict {q : Aster ι Unit → Prop} (g : q ≤ p) : (X.restrict g).KeepsTime :=
  ⟨h.laws.restrict g, fun s => h.tame (s.incl g)⟩

variable [Linear ℝ C] [CostLinear ℝ C]

lemma time_center (s : a.Socket) (hj : s.j = a.center) :
    (h.clock s).time = 0 := by
  have t := h.touch s (l := 0) (r := 0) (by simp [hj])
  simpa using t.time

lemma exp_center (s : a.Socket) (hj : s.j = a.center) :
    (h.clock s).exp = 𝟙 _ :=
  Clock.exp_of_zero _ (h.time_center s hj)

lemma time_congr (x y : a.Socket) (hy : x.j = y.j) :
    (h.clock x).time = (h.clock y).time := by
  have t := (h.tracks_self x y hy).time
  rw [Category.comp_id,Category.id_comp] at t
  exact t

lemma exp_congr (x y : a.Socket) (hy : x.j = y.j) :
    (h.clock x).exp = (h.clock y).exp := by
  have t := (h.tracks_self x y hy).exp
  rwa [(PMCat.static C).map_id, Category.id_comp, Category.comp_id] at t

@[reassoc]
lemma exp_cut (x : a.Socket) {s} (hs : IsSector a.face s) :
    (h.clock x).exp ≫ (PMCat.static C).map (X.cut a s) =
      (PMCat.static C).map (X.cut a s) ≫ (h.clock x).exp :=
  Clock.exp_square _ _ rfl (fun _ => h.cut_comm (x.stripe_sector _) hs)

/-- Compose every change of center with the clock of the old center,
in the new frame. -/
@[instance_reducible]
def twist : Pond p W (PMCat C) where
  obj a := (PMCat.static C).obj (X.obj a)
  arr f := (PMCat.static C).map (X.arr f) ≫ (h.clock (Step.arr (W := W) f).socket).exp
  cut a s := (PMCat.static C).map (X.cut a s)
  inv g := (PMCat.static C).map (X.inv g)
  remove m _ _ _ _ g := (PMCat.static C).map (X.remove m g)

lemma twist_arr (f : a ≤ b) :
    h.twist.arr f = (PMCat.static C).map (X.arr f) ≫ (h.clock (Step.arr (W := W) f).socket).exp :=
  rfl

lemma twist_arr_same (f : a ≤ b) (hc : a.center = b.center) :
    h.twist.arr f = (PMCat.static C).map (X.arr f) := by
  rw [twist_arr,h.exp_center _ hc,Category.comp_id]

lemma twist_step_same (e : Step p W a b) (hc : a.center = b.center) :
    h.twist.step e = (PMCat.static C).map (X.step e) := by
  cases e with
  | arr f => exact h.twist_arr_same f hc
  | _ => rfl

lemma twist_step (e : Step p W a b) :
    h.twist.step e = (PMCat.static C).map (X.step e) ≫ (h.clock e.socket).exp := by
  by_cases hc : a.center = b.center
  · rw [h.exp_center _ hc, Category.comp_id, h.twist_step_same e hc]
  cases e with
  | arr => rfl
  | cut => exact (hc rfl).elim
  | inv _ g => exact (hc g.center.symm).elim
  | remove _ _ _ g => exact (hc g.center).elim

lemma head_step (e : Step p W a b) :
    (PMCat.head C).map (h.twist.step e) = X.step e := by
  rw [twist_step,(PMCat.head C).map_comp,Clock.head_exp,Category.comp_id]
  rfl

lemma twist_relabel {N : Type} (s : N → M) :
    (h.relabel s).twist = h.twist.relabel s := rfl

lemma twist_restrict {q : Aster ι Unit → Prop} (g : q ≤ p) :
    (h.restrict g).twist = h.twist.restrict g := rfl

private lemma twist_arr_trans (f : a ≤ b) (g : b ≤ c) :
    h.twist.arr (f.trans g) = h.twist.arr f ≫ h.twist.arr g := by
  rw [twist_arr,twist_arr,twist_arr,Category.assoc,h.arr_trans f g,
    (PMCat.static C).map_comp,Category.assoc]
  exact congrArg (_ ≫ ·) ((h.carries _ g _ _ rfl rfl).exp_zero (h.sync _ _)).symm

private lemma twist_arr_cut (f : a ≤ b) {s} (hs : IsSector a.face s) :
    h.twist.arr f ≫ h.twist.cut b s = h.twist.cut a s ≫ h.twist.arr f := by
  change _ ≫ (PMCat.static C).map (X.cut b s) = (PMCat.static C).map (X.cut a s) ≫ _
  rw [twist_arr,Category.assoc,h.exp_cut _ (hs.mono f.1),
    ← (PMCat.static C).map_comp_assoc,h.arr_cut f hs,(PMCat.static C).map_comp,Category.assoc]

private lemma twist_remove_arr (m : M) {a' b' : Test p} {j r}
    (s : a.Cover b j r (W m)) (t : a'.Cover b' j r (W m))
    (f : a ≤ a') (g : b ≤ b') :
    h.twist.remove m s ≫ h.twist.arr f = h.twist.arr g ≫ h.twist.remove m t := by
  change (PMCat.static C).map (X.remove m s) ≫ _ = _ ≫ (PMCat.static C).map (X.remove m t)
  rw [twist_arr,twist_arr, ← (PMCat.static C).map_comp_assoc, h.remove_arr m s t f g,
    (PMCat.static C).map_comp, Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (h.tracks m t _ _ s.center).exp.symm

lemma twist_laws : h.twist.Laws := by
  have l := h.laws.map (PMCat.static C)
  exact {
    arr_refl a := (h.twist_arr_same _ rfl).trans (l.arr_refl a)
    arr_trans := h.twist_arr_trans
    cut_empty := l.cut_empty
    cut_univ := l.cut_univ
    cut_inter := l.cut_inter
    cut_compl := l.cut_compl
    support := l.support
    arr_cut := h.twist_arr_cut
    arr_inv g := by rw [h.twist_arr_same _ g.center]; exact l.arr_inv g
    inv_arr g := by rw [h.twist_arr_same _ g.center]; exact l.inv_arr g
    section_remove m _ _ _ _ g := by
      rw [h.twist_arr_same _ g.center.symm]
      exact l.section_remove m g
    remove_arr m := h.twist_remove_arr m
    remove_cut := l.remove_cut
    remove_comm := l.remove_comm
  }

lemma twist_split (hs : X.toSlice.Split) : h.twist.toSlice.Split := by
  intro _ _ g
  rw [h.twist_arr_same _ g.center]
  exact hs.map (PMCat.static C) g

/-- Maps intertwine the twist. -/
@[instance_reducible]
def twistMap (k : Y.KeepsTime) (f : X ⟶ Y) : h.twist ⟶ k.twist where
  app a := (PMCat.static C).map (f.app a)
  naturality e := by
    rw [twist_step,twist_step,Category.assoc,
      (h.clock e.socket).exp_square (f := f.app _) (k.clock e.socket) rfl
        (fun n => f.slice.cut (e.socket.stripe_sector n)),
      ← (PMCat.static C).map_comp_assoc,f.naturality,(PMCat.static C).map_comp,Category.assoc]

end KeepsTime
end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps

/-!
# Call and degree of sums and columns

For any two frames with bounded-above degrees, the call of their sum
is the sum of calls. A column chart with bounded-above one-row degree
has call in columns proportional to their count.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length]
variable {S T : Shell C} {d : Chart S ℝ} {e : Chart T ℝ}


namespace Corr

variable {A : S.F} {B : T.F} {f : C.Arr}
  (h : d.Corr e A B f) (hd : d.Law)
include h hd

theorem score_map {x} (hx : d.Reg A x) (t) :
    (e.D B).score t (f.map x) = (d.D A).score t x := by
  unfold Deg.score
  rw [h.iso.mono.len_map (by rw [h.on.src]; exact hd.le hx)]
  exact congrArg (· - _) (h.eq hx)

theorem H (he : e.Law) :
    (e.D B).H = (d.D A).H := by
  funext t
  exact Deg.H_eq_of_scores
    (fun _ hx => ⟨_, (h.inv he).map he hx, ((h.inv he).score_map he hx _).symm⟩)
    (fun _ hx => ⟨_, h.map hd hx, h.score_map hd hx _⟩)

omit hd [C.Length] in
theorem feasible (he : e.Law) (ha : (d.D A).Feasible) : (e.D B).Feasible where
  nonempty := ⟨_, he.full h.ok_tgt⟩
  bdd := by
    obtain ⟨b,hb⟩ := ha.bdd
    exact ⟨b, fun _ hx => ((h.inv he).eq hx).symm.trans_le (hb ((h.inv he).map he hx))⟩
  host := ⟨_, fun _ => he.le⟩

end Corr

theorem Isom.H {A B : S.F} {f} (h : d.Isom A B f) (hd : d.Law) :
    (d.D B).H = (d.D A).H :=
  (h.toMatch hd).H hd hd

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.len_comap_inl_add_map_snd {X Y : C.Ob} {x : C.Cut}
    (hx : x ≤ (X ⊞ Y).full) :
    len ((X.inl Y).comap x) + len ((X.snd Y).map x) = len x := by
  rw [(X.mono_inl Y).len_comap, Arr.len_map hx, gap_eq, Ob.ker_snd, Ob.im_inl]
  rw [inf_comm _ x]
  abel

namespace Law

variable (hd : d.Law) {A B : S.F}
include hd

omit [C.Length] in
lemma ok_of_feasible (h : (d.D A).Feasible) : S.Ok A :=
  hd.ok h.nonempty.choose_spec

theorem score_box {x y} (hx : d.Reg A x) (hy : d.Reg B y) (t) :
    (d.D (S.plus A B)).score t ((S.η A).box (S.η B) x y)
      = (d.D A).score t x + (d.D B).score t y := by
  unfold Deg.score
  rw [Ob.len_box (hd.le hx) (hd.le hy), mul_add, ← add_sub_add_comm]
  exact congrArg (· - _) (hd.deg_box hx hy)

omit [C.Length] in
theorem feasible_plus (ha : (d.D A).Feasible) (hb : (d.D B).Feasible) :
    (d.D (S.plus A B)).Feasible where
  nonempty := ⟨_, hd.box ha.nonempty.choose_spec hb.nonempty.choose_spec⟩
  bdd := by
    obtain ⟨a,ha'⟩ := ha.bdd
    obtain ⟨b,hb'⟩ := hb.bdd
    refine ⟨a+b, fun _ hx => ?_⟩
    obtain ⟨h,k,le⟩ := hd.separate_left (hd.ok_of_feasible ha) (hd.ok_of_feasible hb) hx
    exact le.trans (add_le_add (ha' h) (hb' k))
  host := ⟨_, fun _ => hd.le⟩

theorem H_plus (ha : (d.D A).Feasible) (hb : (d.D B).Feasible) (t) :
    (d.D (S.plus A B)).H t = (d.D A).H t + (d.D B).H t := by
  have hp := hd.feasible_plus ha hb
  apply le_antisymm
  · refine hp.H_le_iff.mpr fun x hx => ?_
    obtain ⟨h,k,le⟩ := hd.separate_left (hd.ok_of_feasible ha) (hd.ok_of_feasible hb) hx
    apply le_trans _ (add_le_add (ha.score_le_H t h) (hb.score_le_H t k))
    unfold Deg.score
    have e := hd.le hx
    rw [S.eta_plus] at e
    rw [← add_sub_add_comm, ← mul_add, Ob.len_comap_inl_add_map_snd e]
    exact sub_le_sub_right le _
  · rw [← le_sub_iff_add_le]
    refine ha.H_le_iff.mpr fun x hx => ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine hb.H_le_iff.mpr fun y hy => ?_
    rw [le_sub_iff_add_le', ← hd.score_box hx hy]
    exact hp.score_le_H t (hd.box hx hy)

end Law

variable {W : C.Ob} {c : Chart W.columnShell ℝ}

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col.rk_total (A : W.Col) :
    A.total.rk = Nat.card A.I * W.rk := by
  let := Fintype.ofFinite A.I
  rw [Ob.Col.total, Stack.rk_total]
  simp only [A.part, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

namespace Columns

variable (hc : c.Columns) (hl : c.Law)
include hc hl

omit [C.Length] in
theorem induction (P : W.Col → Prop)
    (empty : P (W.colsCol (Fin 0)))
    (plus : ∀ A, P A → P (A.plus W.oneCol))
    (corr : ∀ {A B} {f}, c.Isom A B f → Nat.card A.I = Nat.card B.I → P A → P B)
    (A : W.Col) : P A := by
  have transfer {A B : W.Col} (h : Nat.card A.I = Nat.card B.I) : P A → P B := by
    obtain ⟨e⟩ := Finite.card_eq.mp h
    exact corr (hc.isom_compare hl A B (.refl _) e) h
  generalize he : Nat.card A.I = n
  induction n generalizing A with
  | zero =>
    refine transfer ?_ empty
    rw [he]
    exact Nat.card_fin 0
  | succ n ih =>
    let B := W.colsCol (Fin n)
    refine transfer ?_ (plus B (ih B (Nat.card_fin _)))
    rw [he]
    change Nat.card (Fin n ⊕ Unit) = _
    simp

section
omit [C.Length]
omit hc hl in
private lemma empty_full : (W.colsCol (Fin 0)).total.full = ⊥ := by
  refine le_bot_iff.mp (fun x hx => Cut.mem_bot.mpr ?_)
  exact (W.colsStack (Fin 0)).el_ext hx (Cut.zero_mem _) fun i => Fin.elim0 i

omit hc in
private lemma reg_empty {x : C.Cut} (hx : c.Reg (W.colsCol (Fin 0)) x) : x = ⊥ :=
  le_bot_iff.mp ((hl.le hx).trans (le_of_eq empty_full))

theorem d_card (A : W.Col) :
    c.d A = Nat.card A.I * c.d W.oneCol := by
  refine hc.induction hl (fun A => c.d A = Nat.card A.I * c.d W.oneCol) ?_ ?_ ?_ A
  · change c.deg _ (W.colsCol (Fin 0)).total.full = Nat.card (Fin 0) * _
    rw [empty_full, hl.deg_bot (by trivial)]
    simp
  · intro B h
    rw [← W.columnShell_plus, hl.d_plus B.ok W.oneCol.ok, h]
    change _ = (Nat.card (B.I ⊕ Unit) : ℝ) * _
    simp [add_mul]
  · intro A B _ hi he h
    rw [hi.d_eq hl, h, he]

theorem feasible (ha : c.row.Feasible) (A : W.Col) : (c.D A).Feasible := by
  refine hc.induction hl (fun A => (c.D A).Feasible) ?_ ?_ ?_ A
  · refine ⟨⟨_,hl.bot trivial⟩, ⟨0, fun x hx => ?_⟩, ⟨_,fun _ => hl.le⟩⟩
    rw [reg_empty hl hx]; exact le_of_eq (hl.deg_bot trivial)
  · exact fun _ h => hl.feasible_plus h ha
  · exact fun hi _ => (hi.toMatch hl).feasible hl

end

theorem H (ha : c.row.Feasible) (A : W.Col) (t) :
    (c.D A).H t = Nat.card A.I * c.row.H t := by
  let P (A : W.Col) := (c.D A).H t = Nat.card A.I * c.row.H t
  refine hc.induction hl P ?_ ?_ ?_ A
  · let Z := W.colsCol (Fin 0)
    change (c.D Z).H t = Nat.card (Fin 0) * _
    simp only [Nat.card_fin, Nat.cast_zero, zero_mul]
    have hz : c.Reg Z ⊥ := hl.bot trivial
    have e : (c.D Z).score t ⊥ = 0 := by
      change c.deg Z ⊥ - _ = _
      rw [hl.deg_bot trivial]; simp
    have hf := hc.feasible hl ha Z
    exact le_antisymm
      (hf.H_le_iff.mpr fun _ hx => by rw [reg_empty hl hx, e])
      (e ▸ hf.score_le_H t hz)
  · intro B h
    dsimp only [P] at h ⊢
    rw [← W.columnShell_plus, hl.H_plus (hc.feasible hl ha _) ha, h]
    change _ + c.row.H t = (Nat.card (B.I ⊕ Unit) : ℝ) * _
    simp [add_mul]
  · intro B C _ hi he h
    dsimp only [P] at h ⊢
    rw [hi.H hl, h, he]

end Columns
end OAI.NumberTheory.BSD.RADCOM.Chart

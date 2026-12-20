module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Symmetrize
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Joining
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Limit
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Step
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Assembly of the initial frame and join theory. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet Filter

variable {p q : Finset Pos} {A : HMat ℕ} {x y : Pos} {i j : Set Pos}

private def mass (A : HMat ℕ) (x : Pos) := A.diagonal x.b + A.diagonal x.a

private lemma mass_add (A B : HMat ℕ) (x : Pos) :
    mass (A+B) x = mass A x + mass B x := by
  unfold mass
  rw [HMat.diagonal_add, HMat.diagonal_add, add_add_add_comm]

private lemma mass_outside (h : A.On (marks p)) (hx : x ∉ p) : mass A x = 0 := by
  rw [mass, h.diagonal_eq_zero (mt b_mem_marks.mp hx),
    h.diagonal_eq_zero (mt a_mem_marks.mp hx), add_zero]

private lemma mass_base (hx : x ∈ p) : mass (base p) x = 1 := by
  rw [mass, base, ← Rat.cast_smul_eq_qsmul ℝ, HMat.diagonal_smul, HMat.diagonal_smul]
  norm_num [HMat.diagonal_diagId, hx]

private lemma diag_base (p) : (base p).Diagonal := by
  rw [base, ← Rat.cast_smul_eq_qsmul ℝ]
  exact (HMat.Diagonal.diagId _).smul _

variable {T : Tower} {C : Sheet} [C.Length] {F : Frame T C} {δ : ℝ}

def DiagLaw (F : Frame T C) (p : Finset Pos) : Prop :=
  ∀ A : HMat ℕ, A.PD (marks p) → A.Diagonal →
    F.r (A - base p) = ∏ x ∈ p, mass A x

lemma DiagLaw.one (h : F.DiagLaw p) : F.r 0 = 1 := by
  rw [← sub_self (base p), h _ (pd_base p) (diag_base p)]
  exact Finset.prod_eq_one (fun _ hx => mass_base hx)

lemma DiagLaw.left (h : F.DiagLaw (p ∪ q)) (d : Disjoint p q) : F.DiagLaw p := by
  intro A hp hd
  have eq := h (A+base q) (by rw [marks_union]; exact hp.add_union (pd_base q))
    (hd.add (diag_base q))
  rw [base_union d, add_sub_add_right_eq_sub, Finset.prod_union d] at eq
  rw [eq, Finset.prod_eq_one (s := q), mul_one]
  · refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [mass_add, mass_outside (pd_base q).on (Finset.disjoint_left.mp d hx), add_zero]
  · intro x hx
    rw [mass_add, mass_outside hp.on (Finset.disjoint_right.mp d hx),
      mass_base hx, zero_add]

lemma DiagLaw.mono (h : F.DiagLaw q) (hp : p ⊆ q) : F.DiagLaw p := by
  rw [← Finset.union_sdiff_of_subset hp] at h
  exact h.left Finset.disjoint_sdiff

lemma DiagLaw.tame (h : F.DiagLaw p) : F.Tame p := by
  intro q hq t ht
  have hd : (t • base q).Diagonal := by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact (diag_base q).smul _
  rw [h.one, mul_one, radial, h.mono (Finset.coe_subset.mp hq) _ ((pd_base q).rat_smul ht) hd,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun x hx => ?_)
  rw [mass, ← Rat.cast_smul_eq_qsmul ℝ, HMat.diagonal_smul,
    HMat.diagonal_smul, ← mul_add, ← mass, mass_base hx, mul_one]

variable [C.Linear KB]

structure Started (F : Frame T C) (i : Set Pos) (δ : ℝ) : Prop where
  ready : F.Ready i
  diag {p : Finset Pos} : (↑p : Set Pos) ⊆ i → F.DiagLaw p
  gaps : Gaps F.r i δ

lemma Started.one (h : F.Started i δ) : F.r 0 = 1 :=
  (h.diag (p := ∅) (by simp)).one

private lemma gaps_mono {f} (h : Gaps f i δ) (e : j ⊆ i) : Gaps f j δ :=
  ⟨fun s => h.gap_one (s.mono e), fun s => h.gap_i (s.mono e)⟩

private lemma gaps_local {f} (h : ∀ p : Finset Pos, (↑p : Set Pos) ⊆ i → Gaps f p δ) :
    Gaps f i δ := by
  have sub {x y} (s : Sw i x y) : (↑({x,y} : Finset Pos) : Set Pos) ⊆ i := by
    simp [Set.insert_subset_iff,s.left,s.right]
  have sw {x y} (s : Sw i x y) : Sw ↑({x,y} : Finset Pos) x y :=
    ⟨by simp, by simp, s.kind⟩
  exact ⟨fun s => (h _ (sub s)).gap_one (sw s), fun s => (h _ (sub s)).gap_i (sw s)⟩

lemma Started.mono (h : F.Started i δ) (e : j ⊆ i) : F.Started j δ :=
  ⟨h.ready.mono e, fun hp => h.diag (hp.trans e), gaps_mono h.gaps e⟩

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

section compact
variable [UPTheory] [C.Reg] [C.Compatible KB] [C.Sat] [T.Laws]

lemma start_compact (h : ∀ p : Finset Pos, (↑p : Set Pos) ⊆ i →
    ∃ F : Frame T C, F.Started p δ) :
    ∃ F : Frame T C, F.Started i δ := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨p,hp,cv⟩ := covers_nat U i
  choose Y hs using fun n => h _ (hp n)
  have rd : ∀ᶠ n in U, (Y n).Ready (p n) := .of_forall fun n => (hs n).ready
  have fit := cv.fits rd ⟨1, .of_forall fun n => (hs n).one.le⟩
  obtain ⟨R,hr⟩ := (eventually_returns_linear U C KB).exists
  refine ⟨ulim R Y, fit.ready R cv rd, ?_, ?_⟩
  · intro q hq A hA hd
    exact tendsto_nhds_unique_of_eventuallyEq (fit.rank R ((ok_sub_base.mpr hA).good hq))
      tendsto_const_nhds ((cv.sub hq).mono fun n hq => (hs n).diag hq _ hA hd)
  · exact gaps_local fun _ hq => .of_tendsto (fun _ hu => fit.rank R (hu.good hq))
      ((cv.sub hq).mono fun n hq => gaps_mono (hs n).gaps hq)

def side (c : Color) : Set Pos := {x | x.kind = (0,c)}

lemma start_side [C.Biexact] [C.FullScale] (c : Color)
    (h : ∀ p : Finset Pos, 2 ≤ p.card → (∀ x ∈ p, x.kind = (0,c)) →
      ∃ P : Pen T C, Raw P p δ) :
    ∃ F : Frame T C, F.Started (side c) δ := by
  refine start_compact (fun p hp => ?_)
  let x : Pos := ⟨0,c,0⟩
  let y : Pos := ⟨0,c,1⟩
  let q := p ∪ {x,y}
  have hxy : x ≠ y := by simp [x,y]
  have card : 2 ≤ q.card := by
    simpa [hxy] using Finset.card_le_card (show {x,y} ⊆ q from Finset.subset_union_right)
  have k : ∀ z ∈ q, z.kind = (0,c) := by
    simp only [q,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    rintro z (h | rfl | rfl)
    · exact hp h
    · rfl
    · rfl
  obtain ⟨P,hP⟩ := h q card k
  obtain ⟨F,hf,g,d⟩ := symmetrize k hP
  change F.DiagLaw q at d
  have start : F.Started q δ :=
    ⟨⟨hf,d.tame⟩, fun hr => d.mono (Finset.coe_subset.mp hr), g⟩
  exact ⟨F,start.mono (Finset.coe_subset.mpr Finset.subset_union_left)⟩

end compact

omit [C.Tensor] [C.Rectangle] [C.ProductLength] in
lemma Started.transfer {G : Frame T C} (h : F.Started i δ) (g : G.Ready i)
    (e : ∀ u, Good i u → G.r u = F.r u) : G.Started i δ where
  ready := g
  diag hp A ha hd := by
    rw [e _ ((ok_sub_base.mpr ha).good hp), h.diag hp _ ha hd]
  gaps := gaps_local fun _ hp =>
    (gaps_mono h.gaps hp).congr_ok fun _ hu => (e _ (hu.good hp)).symm

omit [C.Tensor] [C.Rectangle] [C.ProductLength] in
lemma Started.initial (d : Apart i j) (a : F.Started i δ) (b : F.Started j δ)
    (rd : F.Ready (i ∪ j)) (hd : 0 < δ) : Initial (i ∪ j) F where
  ready := rd
  one := a.one
  diag k p A hp hk := by
    by_cases h : (↑p : Set Pos) ⊆ i
    · exact a.diag h _
    apply b.diag
    obtain ⟨x,hx,hi⟩ := Set.not_subset.mp h
    intro y hy
    exact (hp hy).resolve_left fun yi =>
      d yi ((hp hx).resolve_left hi) ((hk y hy).trans (hk x hx).symm)
  gaps := by
    refine ⟨δ,hd,?_⟩
    constructor <;> intro x y s <;> rcases d.sw s with s|s
    · exact a.gaps.gap_one s
    · exact b.gaps.gap_one s
    · exact a.gaps.gap_i s
    · exact b.gaps.gap_i s

lemma initial_exists [UPTheory] [Pen.Laws] [T.Laws] [C.Reg] [C.Compatible KB]
    [C.Biexact] [C.FullScale] [C.Sat] (seed : Seed T C) :
    ∃ F : Frame T C, Initial (cloud {0}) F := by
  obtain ⟨δ,hd,h⟩ := seed
  have start (c) := start_side c (fun p => h p c)
  obtain ⟨A,a⟩ := start .E
  obtain ⟨B,b⟩ := start .M
  have d : Apart (side .E) (side .M) := by
    intro x hx y hy
    change x.kind = _ at hx
    change y.kind = _ at hy
    simp [hx,hy]
  have eq : cloud {0} = side .E ∪ side .M := by
    ext x
    cases e : x.src <;> simp [side, Pos.kind, e]
  obtain ⟨F,f⟩ := exists_join d a.ready b.ready
  rw [eq]
  refine ⟨F, Started.initial d ?_ ?_ f.ready hd⟩
  · refine a.transfer (f.ready.mono Set.subset_union_left) fun u hu => ?_
    unfold r
    rw [← add_zero u, f.obj hu .zero, add_zero, Ob.rk_mul]
    rw [show (B.obj 0).rk = 1 from b.one, mul_one]
  · refine b.transfer (f.ready.mono Set.subset_union_right) fun u hu => ?_
    unfold r
    rw [← zero_add u, f.obj .zero hu, zero_add, Ob.rk_mul]
    rw [show (A.obj 0).rk = 1 from a.one, one_mul]


end OAI.NumberTheory.BSD.RADCOM.SF.Frame

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

public theorem joinTheory [Pen.Laws] : JoinTheory := by
  constructor
  intros
  exact {
    join := exists_join
    weave := weave_join
    initial := initial_exists
  }

end OAI.NumberTheory.BSD.RADCOM.SF.Frame

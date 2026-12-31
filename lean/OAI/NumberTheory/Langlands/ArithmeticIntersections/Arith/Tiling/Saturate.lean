module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Rack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalNeutral

/-!
Shift tower supply and equivariant splitting by neutral diagonal return.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling

open scoped Ac

open Shelf Filter _root_.Topology

section
variable {A : Ac.{0}} [Abel A] {X V X' V' : A} {p : Mor X V}
    {S : Mor V V} {T : Mor X X}

/-- Equivariant section property. -/
def Opens (p : Mor X V) (S : Mor V V) (T : Mor X X) : Prop :=
  ∃ i : Mor V X, i ≫ₐ p = aid _ ∧ S ≫ₐ i = i ≫ₐ T

lemma Opens.change (h : Opens p S T)
    {p' : Mor X' V'} {S' : Mor V' V'} {T' : Mor X' X'}
    (f : Mor X X') (g : IsoA V V')
    (hp : p ≫ₐ g.hom = f ≫ₐ p') (hS : S ≫ₐ g.hom = g.hom ≫ₐ S')
    (hT : T ≫ₐ f = f ≫ₐ T') : Opens p' S' T' := by
  obtain ⟨i,a,b⟩ := h
  refine ⟨g.inv ≫ₐ i ≫ₐ f,?_,?_⟩
  · rw [Mor.seq_assoc,Mor.seq_assoc,← hp,← Mor.seq_assoc _ p,a,Mor.aid_seq,IsoA.inv_hom]
  · apply g.hom_epic.cancel.mp
    rw [← Mor.seq_assoc,← hS,Mor.seq_assoc,IsoA.hom_inv_seq,← Mor.seq_assoc,b]
    simp [hT]

end

lemma opens_of_ret {A B : Ac.{0}} [Abel A] [Abel B] [Measured A] [Measured B]
    [Tensor A] [Tensor B] {D : TFun A B}
    (d : D.HasEMeasuredRetract)
    {X V : A} {p : Mor X V} {S : Mor V V} {T : Mor X X}
    (h : Opens (D.map p) (D.map S) (D.map T)) : Opens p S T := by
  obtain ⟨I,L,_,_,⟨r⟩⟩ := d
  obtain ⟨w,a,b⟩ := h
  refine (show ∀ᶠ _ in L, Opens p S T from ?_).exists.choose_spec
  filter_upwards [r.g.map_seq w (D.map p),r.g.map_seq (D.map S) w,
    r.g.map_seq w (D.map T),r.g.map_aid (D V),r.ret.iso V,
    r.ret.natural p,r.ret.natural S,r.ret.natural T]
    with j e f g u v hp hs ht
  refine Opens.change ?_ (r.ret.back X j) v.iso hp hs ht
  exact ⟨r.g.map w j,by rw [← e,a,u], by rw [← f,← g,b]⟩

section Passenger
variable {I : Type} {U : UFrame I} {A : I → Arith}
    {R : Arith}
    (p : Passage U A R)

lemma soft : Soft p.neutralAF := by
  intro X Y f g h
  apply R.faithful_nObj
  rw [← Passage.mor_neutral,← Passage.mor_neutral]
  exact Bridge.mor_congr _ _ (h.mono fun i e => congrArg _ e)

private lemma map_mass {C D : Ac.{0}} [Abel C] [Abel D] [Measured D]
    {X Y : C} {F : AF C D} (hf : F.Exact) (f : Mor X Y) :
    (len _).rk (F.map f) = len _ (F f.range.obj) := by
  rw [Length.rk,← hf.sub_range]
  exact ((len _).isIso (hf.leftExact.objComp_isIso _)).symm

lemma tendsto_rk {X Y : NSeq U A} (f : Mor X Y) :
    Tendsto (fun i => (len _).rk ((U.seqEval _ i).map f)) U.f
      (𝓝 ((len _).rk (p.neutralAF.map f))) := by
  rw [map_mass p.neutral_exact]
  exact (p.tendsto_len_neutral _).congr fun i => (map_mass (U.seqEval_exact i) f).symm

end Passenger

variable {R : Arith} [Rich R] [LimitsAPI] [DiagonalAPI]

theorem Tiles.splits {X V : R.N} {S : Mor V V} (h : Tiles S)
    (p : Mor X V) (T : Mor X X)
    (hp : T ≫ₐ p = p ≫ₐ S) (w : Mor V X) (hw : w ≫ₐ p = aid _) :
    Opens p S T := by
  let U := UFrame.omega
  obtain ⟨B,L,s,l,_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  choose i a b using h.approx_section p T hp w hw
  let D := (U.diagT R.N).toAF
  let q := U.seqMor (D V) (D X) i
  let f := D.map S ≫ₐ q - q ≫ₐ D.map T
  let F := l.pass.neutralAF
  have z : F.map f = 0 := by
    rw [← (len_faithful _).rk_eq_zero]
    refine le_antisymm (all_mul_small (y := len _ V) ?_) ((len _).rk_nonneg _)
    intro k
    apply le_of_tendsto ((tendsto_rk l.pass f).const_mul (k+1 : ℝ))
    filter_upwards [(eventually_ge_atTop k).filter_mono UFrame.omega_le_atTop] with n hn
    exact le_trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (by exact_mod_cast hn) _) ((len _).rk_nonneg _)) (b n)
  have o : Opens (F.map (D.map p)) (F.map (D.map S)) (F.map (D.map T)) :=
    ⟨F.map q, by
      rw [← F.map_seq,← F.map_aid]
      exact soft l.pass (.of_forall a),
     by simpa only [f,AF.map_sub,AF.map_seq,sub_eq_zero] using z⟩
  let e := d.neutralTI.toAI
  exact opens_of_ret (DiagNRet.ret d) (o.change _ (e.app _) (e.natural p)
    (e.natural S) (e.natural T))

theorem exists_tiling (a : ℝ) (ha : 0 ≤ a) :
    ∃ V : R.N, len _ V = a ∧ ∃ S : Mor V V, Tiles₂ S := by
  let U := UFrame.omega
  obtain ⟨B,L,s,l,_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  choose v hv using fun n : ℕ => AllLengths.exists_len (C := R.N) (a / n.factorial) (by positivity)
  have mass (n) : len _ (stack n.factorial (v n)) = a := by
    rw [mass_stack,hv,mul_div_cancel₀ _ (by positivity)]
  let D : Drum U (fun _ => R.N) := {
    v := v
    n := Nat.factorial
    div k hk := ((eventually_ge_atTop k).filter_mono UFrame.omega_le_atTop).mono
      fun _ => Nat.dvd_factorial hk
    bound := ⟨a,.of_forall fun n => (mass n).le⟩
  }
  have e : len _ (l.pass.neutralAF D.obj) = a :=
    tendsto_nhds_unique (l.pass.tendsto_len_neutral _) (tendsto_const_nhds.congr fun n => (mass n).symm)
  obtain ⟨I,F,_,_,⟨r⟩⟩ := DiagNRet.ret d
  obtain ⟨i,t,x⟩ := (((D.tiles₂_spin (soft l.pass)).emap r.g.toEAF).and
      (r.length (l.pass.neutralAF D.obj))).exists
  exact ⟨_,x.trans e,_,t⟩

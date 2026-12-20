module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.LimTensor
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle

/-!
# Limits of triangles
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Lim
open Filter TopologicalSpace Label

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
    {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D} [F.PP]
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [PseudoMetrizableSpace G]
    {a b c : F.UPLink} {X Y Z : ∀ i, (C i).Ob} {X' Y' Z' : D.Ob}

lemma isProd [SecondCountableTopology G] [StandardBorelSpace G] [Mul G] [ContinuousMul G]
    [CompleteSpace X'.End]
    {L M N : ∀ i, Label (X i).End G} {L' M' N' : Label X'.End G}
    (hl : a.Lim L L') (hm : a.Lim M M') (hn : a.Lim N N')
    (h : ∀ᶠ i in U, IsProd (L i) (M i) (N i)) : IsProd L' M' N' := by
  let J (i) := (L i).pair (M i)
  have e : ∀ᶠ i in U, (J i).fst = L i ∧ (J i).snd = M i ∧ (J i).map (fun x => x.1*x.2) = N i := by
    filter_upwards [h] with i hi
    obtain ⟨K, l, m, n⟩ := hi
    unfold J
    rw [pair_eq l m]
    exact ⟨l, m, n⟩
  have p : a.Lim J (L'.pair M') := pair_right
    (hl.congr (e.mono fun _ k => .of_eq k.1.symm) (.refl _))
    (hm.congr (e.mono fun _ k => .of_eq k.2.1.symm) (.refl _))
  have g := hl.commutes hm (h.mono fun _ k => k.commutes)
  exact ⟨_, Label.fst_pair g, Label.snd_pair g, ((p.map continuous_mul).same
    (hn.congr (e.mono fun _ k => .of_eq k.2.2.symm) (.refl _))).eq⟩

variable [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).ProductLength] [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym]
  {N : ∀ i, Label (X i * Z i).End G} {N' : Label (X'*Z').End G}

lemma insertFactor [Nonempty G] (hn : (a*c).Lim N N')
    (sx : ∀ᶠ i in U, a.src i = X i) (tx : a.tgt = X')
    (sy : ∀ᶠ i in U, b.src i = Y i) (ty : b.tgt = Y')
    (sz : ∀ᶠ i in U, c.src i = Z i) (tz : c.tgt = Z') :
    (a*b*c).Lim (fun i => (N i).insertFactor (Y i)) (N'.insertFactor Y') := by
  subst X' Y' Z'
  have e : (c*b).Arr (b*c) (fun i => (Z i).swap (Y i)) (c.tgt.swap b.tgt) :=
    (Arr.swap c b).congr ((sz.and sy).mono fun _ h => congrArg₂ _ h.1 h.2)
  have f := (Arr.id_of a sx).mul e
  rw [← mul_assoc a, ← mul_assoc a] at f
  exact (hn.tensorRight sy rfl).of_epi f
    (.of_forall fun i => (N i).into_insert_right _) (N'.into_insert_right _) (by wt)

variable [SecondCountableTopology G] [StandardBorelSpace G] [Group G] [ContinuousMul G]
  {L : ∀ i, Label (X i * Y i).End G} {L' : Label (X'*Y').End G}
  {M : ∀ i, Label (Y i * Z i).End G} {M' : Label (Y'*Z').End G}

lemma triangle [CompleteSpace (X'*Y'*Z').End]
    (hl : (a*b).Lim L L') (hm : (b*c).Lim M M') (hn : (a*c).Lim N N')
    (sx : ∀ᶠ i in U, a.src i = X i) (tx : a.tgt = X')
    (sy : ∀ᶠ i in U, b.src i = Y i) (ty : b.tgt = Y')
    (sz : ∀ᶠ i in U, c.src i = Z i) (tz : c.tgt = Z')
    (h : ∀ᶠ i in U, Triangle (L i) (M i) (N i)) :
    Triangle L' M' N' := by
  have e : (a*b*c).Lim (fun i => ((M i).tensorLeft (X i)).rehost (X i * Y i * Z i))
      ((M'.tensorLeft X').rehost (X'*Y'*Z')) := by
    rw [mul_assoc a]
    exact (hm.tensorLeft sx tx).congr (.of_forall fun _ => (rehost_same _ (by wt)).symm)
      (rehost_same _ (by wt)).symm
  exact (hl.tensorRight sz tz).isProd e (hn.insertFactor sx tx sy ty sz tz) h

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Lim

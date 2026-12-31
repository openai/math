module

public import OAI.NumberTheory.Langlands.OC.Input
public import OAI.NumberTheory.Langlands.GraphTrace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Assay

/-!
# Reading syntax in the assay

Assume the coordinate size injective. Every bounded integral matrix lifts to
an assay arrow (large, not necessarily decorated), preserving sharp bounds.
Here `Reads` means literally that evaluating gives that matrix at every
coordinate. No requirements on reading outside the coordinate range.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Read

open scoped Ac
open Filter Graph OC

variable {F : LField} {B : Type} {a : Assay F B}
  [DecorKit] (S : LMS a.fabric.C) (s : Scale)

def size (s : Scale) (i : s.ι) : ℕ+ := ⟨s.K i, s.K_pos i⟩

structure Parsed (x : Syntax) where
  r : Row (decor S).C
  grade : (bare r).grade = a.reg.grade ^ x.grade
  clear : Clear r
  coord (s : Scale) (i : s.ι) : (x.space s).basis i ≃ a.I (bare r).obj (size s i)

variable {S}

namespace Parsed

@[instance_reducible] def unit : Parsed S .unit where
  r := 1
  grade := (pow_zero _).symm
  clear := Clear.one
  coord s i :=
    letI := a.oneI (size s i)
    show Unit ≃ a.I (tUnit a.C) _ from Equiv.ofUnique _ _

@[instance_reducible] def reg : Parsed S .reg where
  r := (decor S).pack (0 : S (a.wrap a.reg))
  grade := (pow_one _).symm
  clear := rfl
  coord s i := a.regI (size s i)

variable {x y : Syntax} (p : Parsed S x) (q : Parsed S y)

lemma same (h : x.grade = y.grade) : p.r.Same q.r :=
  (decor S).same_drop_iff.mp <| a.fabric.same_drop_iff.mp <|
  p.grade.trans ((congrArg (a.reg.grade ^ ·) h).trans q.grade.symm)

@[instance_reducible]
def bip (h : x.grade = y.grade) : Parsed S (.bip x y h) where
  r := (p.same q h).sum
  grade := p.grade.trans (congrArg (a.reg.grade ^ ·) ((max_eq_left h.ge).symm))
  clear := p.clear.sum q.clear _
  coord s i := (Equiv.sumCongr (p.coord s i) (q.coord s i)).trans (a.bipI _ _ _)

lemma is_bare : a.Bare (bare p.r).grade := by
  rw [p.grade]
  generalize x.grade = n
  induction n with
  | zero => rw [pow_zero]; exact a.bare_one
  | succ n ih => rw [pow_succ, a.bare_mul]; exact ⟨ih, a.bare_reg⟩

@[instance_reducible] def uniq : Unique (a.Mix (bare p.r).grade (bare q.r).grade) :=
  a.uniqueMix (.inl p.is_bare)

@[instance_reducible] def mul : Parsed S (.tensor x y) where
  r := p.r * q.r
  grade := (congrArg₂ (· * ·) p.grade q.grade).trans (pow_add _ _ _).symm
  clear := p.clear.mul q.clear
  coord s i :=
    letI := p.uniq q
    (Equiv.prodCongr (p.coord s i) (q.coord s i)).trans <|
      (Equiv.uniqueProd _ _).symm.trans <| a.mulI (bare p.r) (bare q.r) _

lemma coord_mul (i j k) (m : a.Mix (bare p.r).grade (bare q.r).grade) :
    (p.mul q).coord s i (j, k) =
      a.mulI _ _ _ (m, p.coord s i j, q.coord s i k) := by
  rw [(p.uniq q).uniq m]
  rfl

end Parsed

variable (S)

@[instance_reducible] def parse (x : Syntax) : Parsed S x :=
  Syntax.ind .unit .reg (fun _ _ h p q => Parsed.bip p q h)
    (fun _ _ => Parsed.mul) x

variable {S s}

namespace Parsed

variable {x y z z' : Syntax} (p : Parsed S x) (q : Parsed S y)
  (u : Parsed S z) (v : Parsed S z')

abbrev obj := (bare p.r).obj

def Reads (f : Mor p.obj q.obj) (M : Mat (x.space s) (y.space s) F) : Prop :=
  ∀ i j k, a.ev f (size s i) (q.coord s i j) (p.coord s i k) = M i j k

variable {p q u v}
  {M : Mat (x.space s) (y.space s) F} {f : Mor p.obj q.obj}

lemma Reads.add (h : p.Reads q f M)
    {N : Mat (x.space s) (y.space s) F} {g} (k : p.Reads q g N) :
    p.Reads q (f + g) (M + N) := by
  intro i j l
  rw [a.ev_add, Matrix.add_apply, h, k]
  rfl

lemma Reads.seq (h : p.Reads q f M)
    {N : Mat (y.space s) (z.space s) F} {g} (k : q.Reads u g N) :
    p.Reads u (f ≫ₐ g) (M.seq N) := by
  intro i j l
  rw [a.ev_seq, Mat.seq_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← (q.coord s i).sum_comp]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact congrArg₂ (· * ·) (k _ _ _) (h _ _ _)

lemma Reads.tensor (h : p.Reads q f M)
    {N : Mat (z.space s) (z'.space s) F} {g} (k : u.Reads v g N)
    (hp : p.r.Same q.r) (hu : u.r.Same v.r) :
    (p.mul u).Reads (q.mul v) (f ⊗ₐ g) (M.tensor N) := by
  let := p.uniq u
  let := q.uniq v
  rintro i ⟨j, l⟩ ⟨j', l'⟩
  rw [p.coord_mul s u _ _ _ default, q.coord_mul s v _ _ _ default]
  erw [a.ev_tMap (bareSame hp) (bareSame hu) f g]
  rw [ite_eq_left (Subsingleton.elim ..), h, k]
  rfl

lemma Reads.same (h : p.Reads q f M)
    {N : Mat (x.space s) (y.space s) F} {g} (k : p.Reads q g N)
    {i} (hi : M i = N i) : a.ev f (size s i) = a.ev g (size s i) := by
  ext j l
  obtain ⟨_, rfl⟩ := (q.coord s i).surjective j
  obtain ⟨_, rfl⟩ := (p.coord s i).surjective l
  rw [h, k, hi]

variable (s p q u)
lemma reads_id :
    p.Reads p (aid _) (.id (x.space s)) := by
  classical
  intro i j k
  rw [a.ev_aid, Mat.id_apply]
  simp [Matrix.one_apply]

omit [DecorKit] in
private lemma ite_step {T : Type} {b c : T} {P Q : Prop}
    {d : Decidable P} {e : Decidable Q} (h : P ↔ Q) :
    @ite T P d b c = @ite T Q e b c :=
  @if_congr _ _ _ d e _ _ _ _ h rfl rfl

lemma reads_fst (h : x.grade = y.grade) :
    (p.bip q h).Reads p bip.fst (.fst (x.space s) (y.space s)) := by
  intro i j k
  erw [a.ev_fst p.obj q.obj]
  refine ite_step ?_
  change ((p.bip q h).coord s i) (.inl j) = _ ↔ _
  exact ((p.bip q h).coord s i).injective.eq_iff

lemma reads_braid :
    (p.mul q).Reads (q.mul p) (tBraid p.obj q.obj).hom (.braid (x.space s) (y.space s)) := by
  rintro i j ⟨k, l⟩
  let := p.uniq q
  rw [p.coord_mul s q _ _ _ default]
  erw [a.ev_tBraid (bare p.r) (bare q.r)]
  rw [← q.coord_mul]
  refine ite_step ?_
  exact ((q.mul p).coord s i).injective.eq_iff.trans eq_comm

lemma reads_snd (h : x.grade = y.grade) :
    (p.bip q h).Reads q bip.snd (.snd (x.space s) (y.space s)) := by
  intro i j k
  erw [a.ev_snd p.obj q.obj]
  refine ite_step ?_
  change ((p.bip q h).coord s i) (.inr j) = _ ↔ _
  exact ((p.bip q h).coord s i).injective.eq_iff

lemma reads_assoc :
    ((p.mul q).mul u).Reads (p.mul (q.mul u)) (tAssoc p.obj q.obj u.obj).hom
      (.assoc (x.space s) (y.space s) (z.space s)) := by
  rintro i j ⟨⟨k, l⟩, n⟩
  let := p.uniq q
  let := (p.mul q).uniq u
  rw [(p.mul q).coord_mul s u _ _ _ default, p.coord_mul s q _ _ _ default]
  erw [a.ev_tAssoc (bare p.r) (bare q.r) (bare u.r)]
  erw [← q.coord_mul s u i l n, ← p.coord_mul s (q.mul u) i k (l, n)]
  refine ite_step ?_
  exact ((p.mul (q.mul u)).coord s i).injective.eq_iff.trans eq_comm

lemma reads_left :
    ((unit (S := S)).mul p).Reads p (tLUnit p.obj).hom (.lUnit (x.space s)) := by
  rintro i j ⟨k, l⟩
  let := uniq unit p
  rw [coord_mul s unit p _ _ _ default]
  erw [a.ev_tLUnit (bare p.r)]
  refine ite_step ?_
  exact (p.coord s i).injective.eq_iff.trans eq_comm

lemma reads_right :
    (p.mul unit).Reads p (tRUnit p.obj).hom (.rUnit (x.space s)) := by
  rintro i j ⟨k, l⟩
  let := p.uniq unit
  rw [p.coord_mul s unit _ _ _ default]
  erw [a.ev_tRUnit (bare p.r)]
  refine ite_step ?_
  exact (p.coord s i).injective.eq_iff.trans eq_comm

end Parsed

omit [DecorKit] in
private lemma extension {ι κ : Type} {X : κ → Type} [∀ j, Zero (X j)]
    {f : ι → κ} (hf : Function.Injective f) (x : ∀ i, X (f i)) :
    ∃ y : ∀ j, X j, (∀ i, y (f i) = x i) ∧ (∀ j ∉ Set.range f, y j = 0) := by
  have h (j : κ) :
      ∃ y : X j, (∀ i (h : f i = j), y = h ▸ x i) ∧ (j ∉ Set.range f → y = 0) := by
    by_cases h : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      refine ⟨x i, ?_, fun h => (h ⟨i, rfl⟩).elim⟩
      intro k hk
      obtain rfl := hf hk
      rfl
    · exact ⟨0, fun i e => (h ⟨i, e⟩).elim, fun _ => rfl⟩
  choose y h k using h
  exact ⟨y, fun i => h _ i rfl, k⟩

omit [DecorKit] in
private lemma integral (z : F) (h : ∀ v : FinPlace F, v.toPlace.abv z ≤ 1) :
    IsIntegral ℤ z := by
  open _root_.NumberField IsDedekindDomain in
    obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F z
      (fun v => (FinPlace.abv_le_one_iff v z).mp (h v))
  exact y.prop

/-- Lift with sharp archimedean bounds. -/
theorem exists_read {x y} (hs : Function.Injective s.K)
    (p : Parsed S x) (q : Parsed S y)
    {M : Mat (x.space s) (y.space s) F} {b} (h : M.Under b) :
    ∃ f, p.Reads q f M ∧
      (∀ K j k, IsIntegral ℤ (a.ev f K j k)) ∧
      (∀ K (σ : F →+* ℂ) j k, ‖σ (a.ev f K j k)‖ ≤ Real.exp (b * K.val)) ∧
      (∀ K ∉ Set.range (size s), a.ev f K = 0) := by
  have hinj : Function.Injective (size s) := fun _ _ e => hs (congrArg Subtype.val e)
  obtain ⟨N, hn, h0⟩ := extension
    (X := fun K => Matrix (a.I q.obj K) (a.I p.obj K) (↑F)) hinj
    (fun i => (M i).submatrix (q.coord s i).symm (p.coord s i).symm)
  have hd (K j k) : IsIntegral ℤ (N K j k) := by
    by_cases hr : K ∈ Set.range (size s)
    · obtain ⟨i, rfl⟩ := hr
      rw [hn]
      exact integral _ fun v => h.finite i v _ _
    · rw [h0 K hr]
      exact isIntegral_zero
  have ha (K) (σ : F →+* ℂ) (j k) : ‖σ (N K j k)‖ ≤ Real.exp (b * K.val) := by
    by_cases hr : K ∈ Set.range (size s)
    · obtain ⟨i, rfl⟩ := hr
      rw [hn]
      exact h.infinite i (.mk σ) _ _
    · rw [h0 K hr, Matrix.zero_apply, map_zero, norm_zero]
      exact Real.exp_nonneg _
  have hm : MatBD .fast N :=
    { denom := ⟨1, by simpa⟩
      arch :=
        ⟨_, ⟨fun _ => mul_nonneg h.nonneg (Nat.cast_nonneg _),
          ⟨b, fun _ => le_rfl⟩, by simp⟩, ha⟩ }
  obtain ⟨f, hf⟩ := a.full (bareSame (p.same q h.grade)) N hm
  change a.ev (Y := q.obj) (X := p.obj) f = N at hf
  refine ⟨f, ?_, hf.symm ▸ hd, hf.symm ▸ ha, hf.symm ▸ h0⟩
  intro i j k
  rw [hf, hn]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Read

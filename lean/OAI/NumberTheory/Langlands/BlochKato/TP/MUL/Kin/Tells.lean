module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Gear

/-!
# Mask tiles on patches

* Each patch: a plaid of two-axis evaluation maps and (for a good
  representation) unary factorizations consistent in all tiles.
* 'Tells': operator realizing a label via evaluation in almost all patches.
* 'Hall.deterministic': gear uniqueness.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

/-- Lift mask cut comparisons to restrictions. -/
lemma restrict_eq {U V L} (a : F.Covers U L) (b : F.Covers V L)
    {r} {f : F.Op F U r} {g : F.Op F V r}
    (h : ∀ J (i : U ⊆ J) (j : V ⊆ J), f.cut i = g.cut j) :
    f.restrict a = g.restrict b := by
  have c : F.Covers (U ∪ V) L := by
    apply Covers.ofGuards
    rintro z (m | m) p
    · exact a.guard (F.guard_mem m p)
    · exact b.guard (F.guard_mem m p)
  have z := congrArg (Op.restrict · c) (h _ Set.subset_union_left Set.subset_union_right)
  rwa [Op.cut, Op.cut, Op.restrict_restrict, Op.restrict_restrict] at z

namespace Patch

variable {D : Set (HD I K)} (P : Patch F D) (m : Mask F) {x y : ℕ}

def duo (t : Tile P x y) : Duo I K := ⟨x, y, P.buoy x, P.buoy y, P.mesh, t.ne⟩

lemma floats (x) : (P.buoy x).Floats := (P.s x).floats

lemma deck (t : Tile P x y) : F.Covers (P.duo t).cuts P.L := t.covers

def map (t : Tile P x y) : Aqp (P.duo t).cells →+* F.Op F P.L 0 :=
  (Op.restrictRing (P.deck t)).comp (m.map (P.duo t))

def plaid : Plaid (TimeGroup K) P.T (F.Op F P.L 0) where
  atPair t := {
    rel := fun u o => ∃ z, P.map m t z = o ∧
      ∀ n j, z.val n j = u ((P.duo t).tx j, (P.duo t).ty j)
    zero := ⟨_, map_zero _, fun _ _ => rfl⟩
    one := ⟨_, map_one _, fun _ _ => rfl⟩
    add := by
      rintro _ _ _ _ ⟨a, rfl, u⟩ ⟨b, rfl, v⟩
      exact ⟨_, map_add _ _ _, fun n j => congrArg₂ (· + ·) (u n j) (v n j)⟩
    mul := by
      rintro _ _ _ _ ⟨a, rfl, u⟩ ⟨b, rfl, v⟩
      exact ⟨_, map_mul _ _ _, fun n j => congrArg₂ (· * ·) (u n j) (v n j)⟩
    neg := by
      rintro _ _ ⟨a, rfl, u⟩
      exact ⟨_, map_neg _ _, fun n j => congrArg Neg.neg (u n j)⟩
    uniq := by
      rintro _ _ _ ⟨a, rfl, u⟩ ⟨b, rfl, v⟩
      exact congrArg _ (Subtype.ext (funext fun n => funext fun j => (u n j).trans (v n j).symm)) }

variable {m}

lemma map_flip (ok : m.OK) (t : Tile P x y) (z) :
    P.map m t.swap ((P.duo t).flipTo z) = P.map m t z := by
  have h := congrArg (Op.restrict · (P.deck t)) (ok.swap (P.duo t) z)
  rw [Op.cut, Op.restrict_restrict] at h
  exact h

lemma map_left (ok : m.OK) (t : Tile P x y) {w} (u : Tile P x w)
    (z : Aqp (Duo.single (P.buoy x) P.mesh)) :
    P.map m t ((P.duo t).ofLeft z) = P.map m u ((P.duo u).ofLeft z) := by
  by_cases e : y = w
  · subst w; rfl
  exact restrict_eq (P.deck t) (P.deck u)
    fun _ i j => ok.left (P.duo t) w (P.buoy w) u.ne e z i j

lemma unary (ok : m.OK) (x) {f : TimeGroup K → ℝ}
    (h : Cash (I := I) (fun _ _ => f)) :
    ∃ o, (P.plaid m).Unary x f o := by
  let z := Duo.singleArray _ P.mesh @h (P.floats x)
  by_cases e : ∃ y, Tile P x y
  · obtain ⟨y, t⟩ := e
    refine ⟨P.map m t ((P.duo t).ofLeft z),
      fun u => ⟨_, P.map_left ok u t z, fun _ _ => rfl⟩, fun u => ?_⟩
    exact ⟨_, (P.map_flip ok u.swap _).trans (P.map_left ok u.swap t z), fun _ _ => rfl⟩
  · exact ⟨0, fun u => (e ⟨_, u⟩).elim, fun u => (e ⟨_, u.swap⟩).elim⟩

def wearing (ok : m.OK) {l : LieQuotient K} {J : Type} [Fintype J] [DecidableEq J]
    {X : TimeGroup K → Matrix J J ℝ} (one : X 1 = 1)
    (mul : ∀ g h, X (g*h) = X g * X h) (letters : ∀ i j, Letter l (fun g => X g i j)) :
    (P.plaid m).Wearing X where
  one := one
  mul := mul
  up x i j := (P.unary ok x (f := fun g => X g i j) (letters i j).cash).choose
  dn x i j := (P.unary ok x (f := fun g => X (g⁻¹) i j) (letters i j).inv.cash).choose
  forward x i j := (P.unary ok x (letters i j).cash).choose_spec
  back x i j := (P.unary ok x (letters i j).inv.cash).choose_spec

variable {coef : Aqp I →+* F.Op F ∅ 0}

lemma map_pays (pay : m.Pays coef) (t : Tile P x y) (z) :
    P.map m t ((P.duo t).ofRow z) = (coef z).cut (Set.empty_subset _) := by
  change (m.map (P.duo t) _).restrict _ = _
  rw [pay, Op.cut, Op.restrict_restrict]

lemma rel_const (pay : m.Pays coef) (t : Tile P x y) (r : ℝ) :
    ((P.plaid m).atPair t).rel (fun _ => r)
      ((coef (Aqp.const I r)).cut (Set.empty_subset _)) :=
  ⟨_, P.map_pays pay t _, fun _ _ => rfl⟩

end Patch

end

def Exact (p : Duo I K) (f : Hue I K) (z : Aqp p.cells) : Prop :=
  ∀ n j, z.val n j = f n j.1 (p.ζ j)

structure Tells (m : Mask F) (x y : ℕ) (f : Hue I K)
    {D r} (o : F.Op F D r) : Prop where
  ne : x ≠ y
  fee : 0 ≤ r
  test (U) : ∀ᶠ P in patches F U, ∀ (h : F.Covers D P.L) (t : Tile P x y) ⦃z⦄,
    Exact (P.duo t) f z → o.restrict h = (P.map m t z).pay fee

variable {m : Mask F} {x y : ℕ} {f : Hue I K} {D : Set (HD I K)}
  {E : HS I K} {r s : HD I K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma mesh_tendsto : Tendsto Patch.mesh (patches F D) atTop :=
  fun _ h => eventually_patches.mpr (.of_forall fun _ => h)

lemma Hall.tells (H : Hall F) (ne : x ≠ y) (nn : 0 ≤ E) (sh : E.Short)
    {o : F.Op F {seam x y E} r} (g : m.Gear f x y E o) :
    Tells m x y f o := by
  refine ⟨ne, g.fee, fun U => ?_⟩
  filter_upwards [H.eligible ne nn sh, mesh_tendsto.eventually g.eval] with P e k
  intro h t z hz
  have chart : (P.duo t).Charts E := e.elim (fun w => .forward w) (fun w => .backward w)
  change _ = ((m.map _ z).restrict (P.deck t)).pay _
  rw [← Op.restrict_pay]
  apply restrict_eq
  intro J i j
  rw [k _ rfl rfl rfl chart z (.of_forall hz) i j, Op.cut, Op.cut, Op.restrict_pay]

namespace Tells

variable {o : F.Op F D r}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma pay (g : Tells m x y f o) (k : r ≤ s) :
    Tells m x y f (o.pay k) where
  ne := g.ne
  fee := g.fee.trans k
  test U := (g.test U).mono fun _ b h t _ hz => by
    rw [Op.restrict_pay, b h t hz, Op.pay_pay]

lemma restrict (g : Tells m x y f o) {V} (i : F.Covers D V) :
    Tells m x y f (o.restrict i) where
  ne := g.ne
  fee := g.fee
  test U := (g.test U).mono fun _ b h t _ hz => by
    rw [Op.restrict_restrict, b _ t hz]

lemma coef {coef : Aqp I →+* F.Op F ∅ 0} (pay : m.Pays coef)
    (ne : x ≠ y) (z : Aqp I) :
    Tells m x y (fun n i _ => z.val n i) (coef z) where
  ne := ne
  fee := le_rfl
  test _ := .of_forall fun P _ t w eq => by
    have e : w = (P.duo t).ofRow z := Subtype.ext (funext fun n => funext (eq n))
    rw [e, P.map_pays pay, Op.pay_refl]

lemma flip (g : Tells m x y f o) (ok : m.OK) :
    Tells m y x (fun n i a => f n i a⁻¹) o where
  ne := g.ne.symm
  fee := g.fee
  test U := (g.test U).mono fun P b h t z hz => by
    rw [← P.map_flip ok t z]
    apply b _ t.swap
    intro n j
    have e := hz n ((P.duo t.swap).flip j)
    have a : (P.duo t).ζ ((P.duo t.swap).flip j) = ((P.duo t.swap).ζ j)⁻¹ :=
      (P.duo t.swap).ζ_flip j
    dsimp only at e
    rw [a, inv_inv] at e
    exact e

end

lemma eq (g : Tells m x y f o) {o'} (g' : Tells m x y f o')
    (H : Hall F) (cash : Cash f) (b : Bare (hRoad I K) D) : o = o' := by
  apply H.check b
  filter_upwards [tile_eventually g.ne, g.test D, g'.test D] with P t u v
  let z := (P.duo t).cashArray (@cash) (P.floats _) (P.floats _)
  have hz : Exact (P.duo t) f z := fun _ _ => rfl
  exact (u _ t hz).trans (v _ t hz).symm

end Tells

lemma Hall.deterministic (H : Hall F) (l S) : m.Deterministic l S :=
  fun _ _ _ _ _ letter e _ _ g g' =>
    (H.tells e.ne e.nonneg e.short g).eq (H.tells e.ne e.nonneg e.short g')
      H letter.cash (.one e.ne e.nonneg e.short)

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL

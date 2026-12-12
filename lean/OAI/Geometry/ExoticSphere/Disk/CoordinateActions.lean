import OAI.Geometry.ExoticSphere.Disk.EquivariantModules

/-!
Slot maps act on products of coordinates and transport projections onto invariants through twists.
-/

/-!
## Arbitrary wirings and coordinate multiplication

A `EquivariantDiagram` in `WiringLaws` can evaluate on arbitrary slot maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.EquivariantModules
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory Function
open scoped Classical TensorProduct

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {G : Type} [Group G] {O : CoordinateRing G} {r : RegularGroup O}
variable {K : J → Type} [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
variable {s : EquivariantDiagram r K} {bit : ∀ ⦃x y : J⦄, (x ⟶ y) → Bool}
variable {x y z a b : J}

local notation "L" => SlotSystem.slots J

/-! ## Cut shapes -/

namespace Splitting

theorem empty_right (x : J) :
    ∃ (b : J) (q : x ⟶ b), Cuts (𝟙 x) q ∧ IsEmpty (Slot b) := by
  obtain ⟨b, q, hq, e⟩ := HasProjections.proj_exists x ∅
  refine ⟨b, q, ⟨proj_id x, hq, ?_⟩, (HasProjections.proj_inert hq).isEmpty_iff.mpr e⟩
  rw [e, live_id, Set.compl_univ]

theorem exists_split (x : J) (m n : ℕ) (e : arity x = m + n) :
    ∃ (a b : J) (p : x ⟶ a) (q : x ⟶ b), Cuts p q ∧ arity a = m ∧ arity b = n := by
  have : m ≤ (Set.univ : Set (Slot x)).ncard := by
    rw [Set.ncard_univ]
    change m ≤ arity x
    omega
  obtain ⟨t, _, ht⟩ := Set.exists_subset_card_eq this
  obtain ⟨a, p, hp, ep⟩ := HasProjections.proj_exists x t
  obtain ⟨b, q, hq, eq⟩ := HasProjections.proj_exists x tᶜ
  have c : Cuts p q := ⟨hp, hq, by rw [ep, eq]⟩
  have ha : arity a = m := by
    rw [← (HasProjections.proj_inert hp).ncard_live, ep, ht]
  refine ⟨a, b, p, q, c, ha, ?_⟩
  have := c.arity
  omega

theorem reassociate_cut {ab c : J} {i : x ⟶ ab} {h : x ⟶ c}
    {p : ab ⟶ a} {q : ab ⟶ b} (f : Cuts i h) (d : Cuts p q) :
    ∃ (bc : J) (j : x ⟶ bc) (u : bc ⟶ b) (v : bc ⟶ c),
      Cuts (i ≫ p) j ∧ Cuts u v ∧ j ≫ u = i ≫ q ∧ j ≫ v = h := by
  obtain ⟨bc, j, hj, ej⟩ := HasProjections.proj_exists x (live (i ≫ p))ᶜ
  have g : Cuts (i ≫ p) j := ⟨proj_comp f.fst d.fst, hj, ej⟩
  have eb : live (i ≫ q) = live i ∩ live j := by
    ext s
    by_cases m : s ∈ live i
    · obtain ⟨t, ht⟩ := m
      rw [Set.mem_inter_iff, mem_live_comp ht q, d.compl, ej, Set.mem_compl_iff,
        Set.mem_compl_iff, mem_live_comp ht p]
      exact (and_iff_right (show s ∈ live i from ⟨_, ht⟩)).symm
    · exact iff_of_false (fun h' => m (live_comp_le _ _ h')) (fun h' => m h'.1)
  have sb : live (i ≫ q) ⊆ live j := eb ▸ Set.inter_subset_right
  have sc : live h ⊆ live j := by
    rw [f.compl, ej]
    exact fun _ h' m => h' (live_comp_le _ _ m)
  obtain ⟨u, hu, eu⟩ := ProjectionFrom.exists_restrict ⟨_, j, hj⟩
    ⟨_, i ≫ q, proj_comp f.fst d.snd⟩ sb
  obtain ⟨v, hv, ev'⟩ := ProjectionFrom.exists_restrict ⟨_, j, hj⟩ ⟨_, h, f.snd⟩ sc
  change j ≫ u = i ≫ q at eu
  change j ≫ v = h at ev'
  refine ⟨bc, j, u, v, g, ⟨hu, hv, ?_⟩, eu, ev'⟩
  ext t
  obtain ⟨s, hs, _⟩ := HasProjections.proj_inert hj t
  change slotMap j s = some t at hs
  rw [Set.mem_compl_iff, ← mem_live_comp hs u, ← mem_live_comp hs v, eu, ev',
    eb, f.compl, Set.mem_inter_iff, and_iff_left (show s ∈ live j from ⟨_, hs⟩)]
  rfl

/-- Join two slot functions with common output. -/
def both {W : Type} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (l : Slot a → W) (r : Slot b → W) :
    Slot x → W :=
  ((L).parts c).symm (l, r)

theorem left {W : Type} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (l : Slot a → W) (r : Slot b → W) :
    (both c l r) ∘ (L).sourceSlot c.fst = l :=
  congrArg Prod.fst (((L).parts c).apply_symm_apply (l, r))

theorem right {W : Type} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (l : Slot a → W) (r : Slot b → W) :
    (both c l r) ∘ (L).sourceSlot c.snd = r :=
  congrArg Prod.snd (((L).parts c).apply_symm_apply (l, r))

end Splitting

/-- Lifting a square on slots to a strict square on one side of a cut. -/
theorem lift_square {a' b' : J} {p : x ⟶ a} {q : x ⟶ b}
    {p' : y ⟶ a'} {q' : y ⟶ b'}
    (c : Cuts p q) (c' : Cuts p' q') {f : x ⟶ y} (hf : Active f)
    (l : Slot a → Slot a') (m : Slot b → Slot b')
    (el : (L).targetSlot hf ∘ (L).sourceSlot c.fst = (L).sourceSlot c'.fst ∘ l)
    (em : (L).targetSlot hf ∘ (L).sourceSlot c.snd = (L).sourceSlot c'.snd ∘ m) :
    ∃ (g : a ⟶ a') (hg : Active g),
      f ≫ p' = p ≫ g ∧ (L).targetSlot hg = l := by
  have h : live (f ≫ p') = live p := by
    ext t
    obtain ⟨i, rfl⟩ := ((L).sum c).surjective t
    cases i with
    | inl i =>
      have ht : (L).targetSlot hf ((L).sourceSlot c.fst i) = (L).sourceSlot c'.fst (l i) :=
        congrFun el i
      change (L).sourceSlot c.fst i ∈ _ ↔ (L).sourceSlot c.fst i ∈ _
      have hw : slotMap f ((L).sourceSlot c.fst i) = _ := (L).loc_active hf _
      rw [mem_live_comp hw, ht]
      exact iff_of_true ⟨_, (L).loc_sourceSlot c'.fst _⟩ ⟨_, (L).loc_sourceSlot c.fst _⟩
    | inr i =>
      have ht : (L).targetSlot hf ((L).sourceSlot c.snd i) = (L).sourceSlot c'.snd (m i) :=
        congrFun em i
      change (L).sourceSlot c.snd i ∈ _ ↔ (L).sourceSlot c.snd i ∈ _
      have hw : slotMap f ((L).sourceSlot c.snd i) = _ := (L).loc_active hf _
      rw [mem_live_comp hw, ht, c'.flip.compl, c.flip.compl]
      exact not_congr
        (iff_of_true (show _ ∈ live q' from ⟨_, (L).loc_sourceSlot c'.snd _⟩)
          (show _ ∈ live q from ⟨_, (L).loc_sourceSlot c.snd _⟩))
  obtain ⟨w, u, g, hu, hg, e⟩ := HasProjections.factor (f ≫ p')
  obtain ⟨rfl, he⟩ := HasProjections.proj_unique c.fst hu (by
    rw [← h, ← e, hg.live_comp])
  simp only [eqToHom_refl, Category.comp_id] at he
  subst u
  exact ⟨g, hg, e.symm, funext fun i => (L).sourceSlot_injective c'.fst
    (((L).square hf hg c.fst c'.fst e.symm i).symm.trans (congrFun el i))⟩

structure WiringLaws (s : EquivariantDiagram r K) (bit : ∀ ⦃x y : J⦄, (x ⟶ y) → Bool) where
  mode : Bool
  comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    bit (f ≫ g) = (bit f ^^ bit g)
  proj {x y : J} {p : x ⟶ y} (hp : Projects p) :
    bit p = false
  clip {x y : J} (f : x ⟶ y) : bit f = (bit f && mode)
  exists_arity (n : ℕ) : ∃ x : J, arity x = n
  route {x y : J} (τ : Bool) (d : Slot x → Slot y) :
    ∃ (f : x ⟶ y) (hf : Active f),
      bit f = (τ && mode) ∧ (L).targetSlot hf = d
  same {x y : J} {f g : x ⟶ y} (hf : Active f) (hg : Active g)
      (b : bit f = bit g) (e : slotMap f = slotMap g) :
    s.map hf = s.map hg

namespace WiringLaws

variable (A : WiringLaws s bit)

noncomputable def move (τ : Bool) (d : Slot x → Slot y) : K x →ₗ[ℂ] K y :=
  s.map ((A.route τ d).choose_spec.choose)

theorem via (τ : Bool) (d : Slot x → Slot y)
    {f : x ⟶ y} (hf : Active f)
    (b : bit f = (τ && A.mode)) (e : (L).targetSlot hf = d) :
    A.move τ d = s.map hf := by
  obtain ⟨b', e'⟩ := (A.route τ d).choose_spec.choose_spec
  unfold move
  apply A.same _ _ (b'.trans b.symm)
  have w {g : x ⟶ y} (hg : Active g) :
      slotMap g = fun i => some ((L).targetSlot hg i) :=
    funext ((L).loc_active hg)
  rw [w (A.route τ d).choose_spec.choose, w hf, e', e]

theorem via_bit {f : x ⟶ y} (hf : Active f) :
    A.move (bit f) ((L).targetSlot hf) = s.map hf :=
  A.via _ _ hf (A.clip f) rfl

theorem move_id (k : K x) : A.move false id k = k := by
  rw [A.via false id (Active.id x) (A.proj (proj_id x)) (funext ((L).targetSlot_id)), s.map_id]

theorem move_move (σ τ : Bool) (d : Slot x → Slot y) (e : Slot y → Slot z)
    (k : K x) :
    A.move τ e (A.move σ d k) = A.move (σ ^^ τ) (e ∘ d) k := by
  obtain ⟨f, hf, bf, ef⟩ := A.route σ d
  obtain ⟨g, hg, bg, eg⟩ := A.route τ e
  rw [A.via σ d hf bf ef, A.via τ e hg bg eg,
    A.via (σ ^^ τ) (e ∘ d) (hf.comp hg)]
  · exact (s.map_comp hf hg k).symm
  · rw [A.comp, bf, bg]
    cases A.mode <;> simp
  · funext i
    rw [(L).targetSlot_comp hf hg, ef, eg]
    rfl

theorem move_act (τ : Bool) (d : Slot x → Slot y) (g h : Slot y → G)
    (k : K x) :
    A.move τ d (s.act x (g ∘ d, h ∘ d) k) = s.act y (g, h) (A.move τ d k) := by
  obtain ⟨f, hf, b, rfl⟩ := A.route τ d
  rw [A.via _ _ hf b rfl]
  exact s.map_act hf g h k

variable {z' : G →* G} {hz : IsRegular O O z'} {S : ∀ x, K x →ₗ[ℂ] K x}

theorem twist_move (b : s.RespectsAutomorphism hz S) (τ : Bool) (d : Slot x → Slot y) (k : K x) :
    S y (A.move τ d k) = A.move τ d (S x k) := by
  obtain ⟨f, hf, bf, ef⟩ := A.route τ d
  rw [A.via _ _ hf bf ef, b.map]

/-- Naturality for arbitrary total wirings. -/
theorem natural {a' b' : J} {p : x ⟶ a} {q : x ⟶ b}
    {p' : y ⟶ a'} {q' : y ⟶ b'} (c : Cuts p q) (c' : Cuts p' q')
    (τ : Bool) (d : Slot x → Slot y)
    (l : Slot a → Slot a') (m : Slot b → Slot b')
    (el : d ∘ (L).sourceSlot c.fst = (L).sourceSlot c'.fst ∘ l)
    (em : d ∘ (L).sourceSlot c.snd = (L).sourceSlot c'.snd ∘ m)
    (k : K a) (φ : productCoordinates O b) :
    A.move τ d (s.join c k φ) =
      s.join c' (A.move τ l k) (reindex O m φ) := by
  obtain ⟨f, hf, bf, rfl⟩ := A.route τ d
  obtain ⟨g, hg, eg, rfl⟩ := lift_square c c' hf l m el em
  obtain ⟨h, hh, eh, rfl⟩ := lift_square c.flip c'.flip hf m _ em el
  have bg : bit g = (τ && A.mode) := by
    have := congrArg (@bit _ _) eg.symm
    simpa only [A.comp, A.proj c.fst, A.proj c'.fst, bf, Bool.xor_false, Bool.false_xor] using this
  rw [A.via _ _ hf bf rfl, A.via _ _ hg bg rfl]
  exact s.natural c c' hf hg hh eg eh k φ

structure DoubledSlots (x : J) where
  a : J
  b : J
  w : J
  p : w ⟶ a
  q : w ⟶ b
  cut : Cuts p q
  l : Slot x → Slot a
  m : Slot x → Slot b
  fold : Slot w → Slot x
  left : (fold ∘ (L).sourceSlot cut.fst) ∘ l = id
  right : (fold ∘ (L).sourceSlot cut.snd) ∘ m = id

def matchSlot {x y : J} (e : arity x = arity y) : Slot x ≃ Slot y := by
  letI := Fintype.ofFinite (Slot x)
  letI := Fintype.ofFinite (Slot y)
  exact Fintype.equivOfCardEq (by simpa [arity, Nat.card_eq_fintype_card] using e)

include A in
private theorem doubledSlots_exists (x : J) : Nonempty (DoubledSlots x) := by
  obtain ⟨w, hw⟩ := A.exists_arity (arity x + arity x)
  obtain ⟨a, b, p, q, c, ha, hb⟩ := Splitting.exists_split w _ _ hw
  let l := matchSlot ha.symm
  let m := matchSlot hb.symm
  refine ⟨⟨a, b, w, p, q, c, l, m, Splitting.both c l.symm m.symm, ?_, ?_⟩⟩
  · rw [Splitting.left]
    exact l.symm_comp_self
  · rw [Splitting.right]
    exact m.symm_comp_self

def doubledSlots (x : J) : DoubledSlots x := (A.doubledSlots_exists x).some

def mul (x : J) : K x →ₗ[ℂ] productCoordinates O x →ₗ[ℂ] K x :=
  let t := A.doubledSlots x
  LinearMap.mk₂ ℂ (fun k φ =>
      A.move false t.fold (s.join t.cut (A.move false t.l k) (reindex O t.m φ)))
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)

theorem mul_def (t : DoubledSlots x) (ht : t = A.doubledSlots x) (k : K x)
    (φ : productCoordinates O x) :
    A.mul x k φ =
      A.move false t.fold (s.join t.cut (A.move false t.l k) (reindex O t.m φ)) := by
  subst t
  rfl

omit [Group G] in
theorem re_id (φ : productCoordinates O x) : reindex O id φ = φ :=
  ev_ext fun _ => rfl

omit [Group G] in
theorem re_re (d : Slot x → Slot y) (e : Slot y → Slot z) (φ : productCoordinates O x) :
    reindex O e (reindex O d φ) = reindex O (e ∘ d) φ :=
  ev_ext fun _ => rfl

/-- Folding from the two sides of *any* cut yields multiplication. -/
theorem fold {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (τ : Bool) (d : Slot x → Slot y) (k : K a) (φ : productCoordinates O b) :
    A.move τ d (s.join c k φ) =
      A.mul y (A.move τ (d ∘ (L).sourceSlot c.fst) k)
        (reindex O (d ∘ (L).sourceSlot c.snd) φ) := by
  let t := A.doubledSlots y
  let l := t.l ∘ (d ∘ (L).sourceSlot c.fst)
  let m := t.m ∘ (d ∘ (L).sourceSlot c.snd)
  let h := Splitting.both c ((L).sourceSlot t.cut.fst ∘ l) ((L).sourceSlot t.cut.snd ∘ m)
  have el : h ∘ (L).sourceSlot c.fst = (L).sourceSlot t.cut.fst ∘ l := Splitting.left ..
  have em : h ∘ (L).sourceSlot c.snd = (L).sourceSlot t.cut.snd ∘ m := Splitting.right ..
  have eh : t.fold ∘ h = d := by
    refine ((L).parts c).injective (Prod.ext ?_ ?_)
    · change t.fold ∘ (h ∘ _) = _
      rw [el]
      change ((t.fold ∘ _) ∘ t.l) ∘ _ = _
      rw [t.left]
      rfl
    · change t.fold ∘ (h ∘ _) = _
      rw [em]
      change ((t.fold ∘ _) ∘ t.m) ∘ _ = _
      rw [t.right]
      rfl
  rw [A.mul_def t rfl, re_re, A.move_move, Bool.xor_false,
      ← A.natural c t.cut τ h l m el em, A.move_move, Bool.xor_false, eh]

theorem join_eq {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (k : K a) (φ : productCoordinates O b) :
    s.join c k φ = A.mul x (A.move false ((L).sourceSlot c.fst) k) (fill O c.snd φ) := by
  rw [← A.move_id (s.join c k φ), A.fold]
  rfl

theorem mul_one (k : K x) : A.mul x k 1 = k := by
  obtain ⟨b, q, c, hb⟩ := Splitting.empty_right x
  have h := s.unit c hb k
  have e : (L).sourceSlot c.fst = id := funext ((L).sourceSlot_id)
  rw [A.join_eq, map_one, e, A.move_id] at h
  exact h

theorem move_mul (τ : Bool) (d : Slot x → Slot y) (k : K x) (φ : productCoordinates O x) :
    A.move τ d (A.mul x k φ) = A.mul y (A.move τ d k) (reindex O d φ) := by
  let t := A.doubledSlots x
  rw [A.mul_def t rfl, A.move_move, Bool.false_xor, A.fold, A.move_move,
    Bool.false_xor, re_re]
  have hl : ((d ∘ t.fold) ∘ (L).sourceSlot t.cut.fst) ∘ t.l = d :=
    congrArg (d ∘ ·) t.left
  have hr : ((d ∘ t.fold) ∘ (L).sourceSlot t.cut.snd) ∘ t.m = d :=
    congrArg (d ∘ ·) t.right
  rw [hl, hr]

private theorem proj_restrict {p : x ⟶ a} {q : a ⟶ b} {t : x ⟶ b}
    (hp : Projects p) (hq : Projects q) (ht : Projects t) (e : p ≫ q = t)
    (h : Slot x → Slot y) :
    (h ∘ (L).sourceSlot hp) ∘ (L).sourceSlot hq = h ∘ (L).sourceSlot ht := by
  subst t
  exact congrArg (h ∘ ·) (funext ((L).sourceSlot_comp hp hq)).symm

theorem assoc_via {ab c : J} {i : x ⟶ ab} {h : x ⟶ c}
    {p : ab ⟶ a} {q : ab ⟶ b} (f : Cuts i h) (d : Cuts p q)
    (l : Slot a → Slot y) (m : Slot b → Slot y) (n : Slot c → Slot y)
    (k : K a) (φ : productCoordinates O b) (ψ : productCoordinates O c) :
    A.mul y (A.mul y (A.move false l k) (reindex O m φ)) (reindex O n ψ) =
      A.mul y (A.move false l k) (reindex O m φ * reindex O n ψ) := by
  obtain ⟨bc, j, u, v, g, e, eu, ev'⟩ := Splitting.reassociate_cut f d
  let t := Splitting.both f (Splitting.both d l m) n
  have h₁ : t ∘ (L).sourceSlot f.fst = _ := Splitting.left ..
  have h₂ : t ∘ (L).sourceSlot f.snd = _ := Splitting.right ..
  have hh := congrArg (A.move false t) (s.assoc d e f g rfl eu.symm ev' k φ ψ)
  rw [A.fold, A.fold, A.fold, map_mul, fill, fill, re_re, re_re] at hh
  have hiq := proj_comp f.fst d.snd
  rw [← proj_restrict f.fst d.fst g.fst rfl t,
      proj_restrict g.snd e.fst hiq eu t, proj_restrict g.snd e.snd f.snd ev' t,
      ← proj_restrict f.fst d.snd hiq rfl t,
      h₁, h₂, Splitting.left, Splitting.right] at hh
  exact hh

theorem assoc (k : K y) (φ ψ : productCoordinates O y) :
    A.mul y (A.mul y k φ) ψ = A.mul y k (φ * ψ) := by
  obtain ⟨x, hx⟩ := A.exists_arity (arity y + arity y + arity y)
  obtain ⟨ab, c, i, h, f, hab, hc⟩ := Splitting.exists_split _ _ _ hx
  obtain ⟨a, b, p, q, d, ha, hb⟩ := Splitting.exists_split _ _ _ hab
  let l := matchSlot ha
  let m := matchSlot hb
  let n := matchSlot hc
  have hh := A.assoc_via f d l m n (A.move false l.symm k)
    (reindex O m.symm φ) (reindex O n.symm ψ)
  rw [A.move_move, re_re, re_re, l.self_comp_symm, m.self_comp_symm,
    n.self_comp_symm, Bool.xor_false, A.move_id, re_id, re_id] at hh
  exact hh

theorem reindex_act (d : Slot x → Slot y) (g h : Slot y → G) (φ : productCoordinates O x) :
    reindex O d ((regularProduct r x).twoSided (g ∘ d, h ∘ d) φ) =
      (regularProduct r y).twoSided (g, h) (reindex O d φ) :=
  ev_ext fun _ => rfl

theorem mul_act (g h : Slot x → G) (k : K x) (φ : productCoordinates O x) :
    A.mul x (s.act x (g, h) k) ((regularProduct r x).twoSided (g, h) φ) =
      s.act x (g, h) (A.mul x k φ) := by
  let t := A.doubledSlots x
  rw [A.mul_def t rfl, A.mul_def t rfl, ← A.move_act, ← s.join_act, ← A.move_act]
  rw [← reindex_act (r := r)]
  have hl (g : Slot x → G) :
      (L).part t.cut.fst (g ∘ t.fold) ∘ t.l = g := congrArg (g ∘ ·) t.left
  have hm (g : Slot x → G) :
      (L).part t.cut.snd (g ∘ t.fold) ∘ t.m = g := congrArg (g ∘ ·) t.right
  rw [hl, hl, hm, hm]

theorem twist_mul (b : s.RespectsAutomorphism hz S) (k : K x) (φ : productCoordinates O x) :
    S x (A.mul x k φ) =
      A.mul x (S x k) ((regular_comp hz x).pull φ) := by
  let t := A.doubledSlots x
  have nat : (regular_comp hz _).pull (reindex O t.m φ) =
      reindex O t.m ((regular_comp hz x).pull φ) := ev_ext fun _ => rfl
  rw [A.mul_def t rfl, A.mul_def t rfl, A.twist_move b, b.join, A.twist_move b, nat]

def coordinateModule (x : J) : CoordinateModule (regularProduct r x) (s.act x) where
  mul := A.mul x
  one := A.mul_one
  assoc := A.assoc
  act := A.mul_act

def invariantProjection (x : J) : InvariantProjection (regularProduct r x) (s.act x) :=
  (A.coordinateModule x).invariantProjection

def π (x : J) := (A.invariantProjection x).π

/-! ## Evaluation and functoriality -/

theorem move_mem (τ : Bool) (d : Slot x → Slot y) (k : K x)
    (hk : k ∈ rightInvariants (s.act x)) : A.move τ d k ∈ rightInvariants (s.act y) := by
  intro h
  rw [← A.move_act]
  exact congrArg (A.move τ d) (hk (h ∘ d))

/-- Move invariants along arbitrary slot maps. -/
def mapInvariants (τ : Bool) (d : Slot x → Slot y) :
    rightInvariants (s.act x) →ₗ[ℂ] rightInvariants (s.act y) :=
  (A.move τ d).restrict (fun _ => A.move_mem τ d _)

theorem mapInvariants_id (v : rightInvariants (s.act x)) : A.mapInvariants false id v = v :=
  Subtype.ext (A.move_id v.val)

theorem mapInvariants_mapInvariants (σ τ : Bool) (d : Slot x → Slot y) (e : Slot y → Slot z)
    (v : rightInvariants (s.act x)) :
    A.mapInvariants τ e (A.mapInvariants σ d v) = A.mapInvariants (σ ^^ τ) (e ∘ d) v :=
  Subtype.ext (A.move_move σ τ d e v.val)

theorem mapInvariants_act (τ : Bool) (d : Slot x → Slot y) (g : Slot y → G)
    (v : rightInvariants (s.act x)) :
    A.mapInvariants τ d (diagonalAction (s.act x) (g ∘ d) v) = diagonalAction (s.act y) g
      (A.mapInvariants τ d v) :=
  Subtype.ext (A.move_act τ d g 1 v.val)

theorem π_move (τ : Bool) (d : Slot x → Slot y) (k : K x) :
    A.π y (A.move τ d k) = A.mapInvariants τ d (A.π x k) := by
  apply Subtype.ext
  exact ((A.invariantProjection x).natural (A.invariantProjection y) (A.move τ d) (reindex O d)
    (fun _ => rfl) (A.move_mul τ d) (A.move_mem τ d) k).symm

theorem π_mul (k : K x) (φ : productCoordinates O x) :
    A.π x (A.mul x k φ) = ev 1 φ • A.π x k := (A.invariantProjection x).π_mul k φ

theorem π_join {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (k : K a) (φ : productCoordinates O b) :
    A.π x (s.join c k φ) = ev 1 φ • A.mapInvariants false ((L).sourceSlot c.fst) (A.π a k) := by
  rw [A.join_eq, A.π_mul, A.π_move]
  rfl

theorem twist_mem (b : s.RespectsAutomorphism hz S) (k : K x)
    (hk : k ∈ rightInvariants (s.act x)) : S x k ∈ rightInvariants (s.act x) := by
  intro h
  have h1 : z' ∘ (1 : Slot x → G) = (1 : Slot x → G) := funext fun _ => map_one z'
  rw [← b.act, h1, hk]

def twist (b : s.RespectsAutomorphism hz S) (x : J) :
    rightInvariants (s.act x) →ₗ[ℂ] rightInvariants (s.act x) :=
  (S x).restrict (fun _ => twist_mem b _)

theorem twist_mapInvariants (b : s.RespectsAutomorphism hz S) (τ : Bool) (d : Slot x → Slot y)
    (v : rightInvariants (s.act x)) :
    twist b y (A.mapInvariants τ d v) = A.mapInvariants τ d (twist b x v) :=
  Subtype.ext (A.twist_move b τ d v.val)

theorem twist_π (b : s.RespectsAutomorphism hz S) (k : K x) :
    twist b x (A.π x k) = A.π x (S x k) := by
  have h1 : z' ∘ (1 : Slot x → G) = (1 : Slot x → G) := funext fun _ => map_one z'
  have aug (φ : productCoordinates O x) : ev 1 ((regular_comp hz x).pull φ) = ev 1 φ := by
    change ev (z' ∘ (1 : Slot x → G)) φ = _
    rw [h1]
  apply Subtype.ext
  exact (A.invariantProjection x).natural (A.invariantProjection x) (S x) _ aug (A.twist_mul b)
    (twist_mem b) k

def projectedDiagram : ProjectedDiagram s bit where
  invariantProjection := A.invariantProjection
  map_mul hf k φ := by
    rw [← A.via_bit hf]
    exact A.move_mul _ _ k φ
  map_π hf k := by
    rw [← A.via_bit hf]
    exact congrArg Subtype.val (A.π_move _ _ k).symm
  join_eq c _ hf hb he k φ := by
    rw [← A.via_bit hf, hb, funext he]
    exact A.join_eq c k φ
  twist_π b _ k := congrArg Subtype.val (A.twist_π b k)
  flip _ := A.mapInvariants true id
  flip_involutive x v := by
    rw [A.mapInvariants_mapInvariants]
    exact A.mapInvariants_id v
  flip_act x g v := A.mapInvariants_act true id g v
  π_map_self {x f} hf he k := by
    change A.π x (s.map hf k) = _
    have he' : (L).targetSlot hf = id := funext he
    rw [← A.via_bit hf, he', A.π_move]
    cases bit f
    · exact A.mapInvariants_id _
    · rfl

end WiringLaws

end Disk.EquivariantModules

end

end OAI.Geometry.ExoticSphere

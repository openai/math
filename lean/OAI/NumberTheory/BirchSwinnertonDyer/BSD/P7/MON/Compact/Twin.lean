module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Roots

/-!
# Compact: Pairing models with isometric root data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

open Model

/-- Isometry matching the ambient plane, roots and full weight lattice,
and a compatible choice of simples. -/
structure Twin {E : Submodule ℝ (V n)} (m r : Model E) where
  f : V n ≃ₗᵢ[ℝ] V n
  plane : ∀ a, f a ∈ E ↔ a ∈ E
  roots : ∀ α, f α ∈ r.roots ↔ α ∈ m.roots
  lat : ∀ a, f a ∈ lattice E ↔ a ∈ lattice E
  v : V n
  vmem : v ∈ E
  regular : m.Regular v

abbrev PairM (n : Type) := M n × M n

namespace Twin
variable {E : Submodule ℝ (V n)} {m r : Model E} (t : Twin m r)

def h (a : V n) : PairM n := (D a, D (t.f a))

def rootVec (α : V n) : PairM n := (m.e α, r.e (t.f α))

lemma str_br (x y : PairM n) : star ⁅x, y⁆ = ⁅star y, star x⁆ :=
  Prod.ext (star_lie ..) (star_lie ..)

lemma str_h (a : V n) : star (t.h a) = t.h a :=
  Prod.ext (star_D a) (star_D _)

inductive Pos : PairM n → Prop where
  | simple {α} (hr : m.Simple t.v α) : Pos (t.rootVec α)
  | zero : Pos 0
  | add {x y} : Pos x → Pos y → Pos (x + y)
  | smul (c : ℂ) {x} : Pos x → Pos (c • x)
  | br {x y} : Pos x → Pos y → Pos ⁅x, y⁆

/-- Proposed triangular decomposition: span positive, negative, Cartan. -/
inductive Tri : PairM n → Prop where
  | pos {x} : t.Pos x → Tri x
  | neg {x} : t.Pos x → Tri (star x)
  | cartan {a} (ha : a ∈ E) : Tri (t.h a)
  | add {x y} : Tri x → Tri y → Tri (x + y)
  | smul (c : ℂ) {x} : Tri x → Tri (c • x)

/-- Paired Lie algebra. -/
def J : Submodule ℂ (PairM n) where
  carrier := {x | t.Tri x}
  zero_mem' := Tri.pos .zero
  add_mem' := Tri.add
  smul_mem' := Tri.smul

variable {t} {x y : PairM n} {a α : V n}

lemma Tri.str (hx : t.Tri x) : t.Tri (star x) := by
  induction hx with
  | pos h => exact .neg h
  | neg h => rw [star_star]; exact .pos h
  | cartan h => rw [str_h]; exact .cartan h
  | add _ _ ih jh => rw [star_add]; exact ih.add jh
  | smul _ _ ih => rw [star_smul]; exact .smul _ ih

lemma Pos.minus (hx : t.Pos x) : t.Pos (-x) := by simpa using Pos.smul (-1) hx

lemma Pos.hit (ha : a ∈ E) (hx : t.Pos x) : t.Pos ⁅t.h a, x⁆ := by
  induction hx with
  | @simple α hr =>
    have hh := (t.roots α).mpr hr.1.1
    have e := (eb hh).action ((t.plane a).mpr ha)
    rw [t.f.inner_map_map] at e
    rw [show ⁅t.h a, t.rootVec α⁆ = (⟪α, a⟫ : ℂ) • t.rootVec α from
      Prod.ext ((eb hr.1.1).action ha) e]
    exact .smul _ (.simple hr)
  | zero => rw [lie_zero]; exact .zero
  | add _ _ ih jh => rw [lie_add]; exact ih.add jh
  | smul _ _ ih => rw [lie_smul]; exact .smul _ ih
  | br hx hy ih jh => rw [leibniz_lie]; exact (ih.br hy).add (hx.br jh)

private structure Tight (t : Twin m r) (x : PairM n) : Prop where
  mem : t.Tri x
  hit : ∀ {y}, t.Pos y → t.Pos ⁅x, y⁆

private lemma posTight (hx : t.Pos x) : Tight t x :=
  ⟨.pos hx, fun {_} => hx.br⟩

lemma simple₂ (hr : m.Simple t.v α) : r.Simple (t.f t.v) (t.f α) :=
  (simple_map t.f t.roots).mpr hr

/-- Lowering by a simple negative vector still normalizes positives. -/
private lemma lower (hr : m.Simple t.v α) (hx : t.Pos x) :
    Tight t ⁅x, star (t.rootVec α)⁆ := by
  induction hx with
  | @simple β hb =>
    by_cases eq : α = β
    · subst β
      rw [show ⁅t.rootVec α, star (t.rootVec α)⁆ = t.h α from
        Prod.ext (br_e hr.1.1) (br_e (simple₂ hr).1.1)]
      exact ⟨.cartan (root_mem hr.1.1), fun {_} => Pos.hit (root_mem hr.1.1)⟩
    · have e : ⁅star (t.rootVec α), t.rootVec β⁆ = 0 :=
        Prod.ext (cross t.regular hr hb eq)
          (cross (t.regular.map t.f t.roots) (simple₂ hr) (simple₂ hb) (t.f.injective.ne eq))
      rw [← lie_skew, e, neg_zero]
      exact posTight .zero
  | zero => rw [zero_lie]; exact posTight .zero
  | add _ _ ih jh =>
    rw [add_lie]
    exact ⟨ih.mem.add jh.mem, fun hy => by rw [add_lie]; exact (ih.hit hy).add (jh.hit hy)⟩
  | smul _ _ ih =>
    rw [smul_lie]
    exact ⟨.smul _ ih.mem, fun hy => by rw [smul_lie]; exact .smul _ (ih.hit hy)⟩
  | @br x y hx hy ih jh =>
    rw [lie_lie, ← lie_skew x, ← lie_skew y ⁅x, _⁆, sub_neg_eq_add]
    exact posTight ((jh.hit hx).minus.add (ih.hit hy))

lemma Tri.minus (hx : t.Tri x) : t.Tri (-x) := t.J.neg_mem hx

lemma Pos.brTri (hx : t.Pos x) (hy : t.Tri y) : t.Tri ⁅x, y⁆ := by
  induction hx generalizing y with
  | simple hr =>
    induction hy with
    | pos h => exact .pos (.br (.simple hr) h)
    | neg h =>
      have h' := (lower hr h).mem.str
      rw [str_br, star_star] at h'
      exact h'
    | cartan ha =>
      rw [← lie_skew]
      exact .pos (Pos.hit ha (.simple hr)).minus
    | add _ _ ih jh => rw [lie_add]; exact ih.add jh
    | smul _ _ ih => rw [lie_smul]; exact .smul _ ih
  | zero => rw [zero_lie]; exact .pos .zero
  | add _ _ ih jh => rw [add_lie]; exact (ih hy).add (jh hy)
  | smul _ _ ih => rw [smul_lie]; exact .smul _ (ih hy)
  | br _ _ ih jh =>
    rw [lie_lie, sub_eq_add_neg]
    exact (ih (jh hy)).add (jh (ih hy)).minus

private lemma hitTri (ha : a ∈ E) (hy : t.Tri y) : t.Tri ⁅t.h a, y⁆ := by
  induction hy with
  | pos h => exact .pos (h.hit ha)
  | neg h =>
    have h' := Tri.neg (h.hit ha)
    rw [str_br, str_h] at h'
    rw [← lie_skew]
    exact h'.minus
  | @cartan b _ =>
    have eq : Commute (t.h a) (t.h b) :=
      Prod.ext (commute_diag (D_diag _) (D_diag _)) (commute_diag (D_diag _) (D_diag _))
    rw [Ring.lie_def, eq.eq, sub_self]
    exact .pos .zero
  | add _ _ ih jh => rw [lie_add]; exact ih.add jh
  | smul _ _ ih => rw [lie_smul]; exact .smul _ ih

lemma Tri.br (hx : t.Tri x) (hy : t.Tri y) : t.Tri ⁅x, y⁆ := by
  induction hx with
  | pos h => exact h.brTri hy
  | neg h =>
    have h' := (h.brTri hy.str).str
    rw [str_br, star_star] at h'
    rw [← lie_skew]
    exact h'.minus
  | cartan ha => exact hitTri ha hy
  | add _ _ ih jh => rw [add_lie]; exact ih.add jh
  | smul _ _ ih => rw [smul_lie]; exact .smul _ ih

lemma Jstar (hx : x ∈ t.J) : star x ∈ t.J := Tri.str hx
lemma Jbr (hx : x ∈ t.J) (hy : y ∈ t.J) : ⁅x, y⁆ ∈ t.J := Tri.br hx hy

section
private def Rises (v : V n) (x : M n) : Prop := ∀ i j, v i ≤ v j → x i j = 0

variable {v : V n} {b d : M n}

omit [Fintype n] [DecidableEq n] in
private lemma Rises.add (hb : Rises v b) (hd : Rises v d) : Rises v (b + d) :=
  fun i j h => by rw [Matrix.add_apply, hb i j h, hd i j h, add_zero]

omit [Fintype n] [DecidableEq n] in
private lemma Rises.smul (hb : Rises v b) (c : ℂ) : Rises v (c • b) :=
  fun i j h => by rw [Matrix.smul_apply, hb i j h, smul_zero]

omit [DecidableEq n] in
private lemma Rises.mul (hb : Rises v b) (hd : Rises v d) : Rises v (b * d) := by
  intro i j h
  by_contra ne
  obtain ⟨k, hk, hk'⟩ := mul_entry ne
  rcases le_total (v i) (v k) with hl | hl
  · exact hk (hb _ _ hl)
  · exact hk' (hd _ _ (hl.trans h))

private lemma Rises.br (hb : Rises v b) (hd : Rises v d) : Rises v ⁅b, d⁆ :=
  fun i j h => by rw [Ring.lie_def, Matrix.sub_apply, hb.mul hd i j h, hd.mul hb i j h, sub_self]

private lemma rises (hv : v ∈ E) (hr : m.Simple v α) : Rises v (m.e α) := by
  intro i j h
  by_contra ne
  have hp := hr.1.2
  rw [← (eb hr.1.1).supp.at_gap ne, gap_inner E i j hv] at hp
  exact (sub_pos.mp hp).not_ge h

private lemma positive (hx : t.Pos x) : Rises t.v x.1 ∧ Rises (t.f t.v) x.2 := by
  induction hx with
  | simple hr =>
    exact ⟨rises t.vmem hr, rises ((t.plane _).mpr t.vmem) (simple₂ hr)⟩
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | add _ _ ih jh => exact ⟨ih.1.add jh.1, ih.2.add jh.2⟩
  | smul _ _ ih => exact ⟨ih.1.smul _, ih.2.smul _⟩
  | br _ _ ih jh => exact ⟨ih.1.br jh.1, ih.2.br jh.2⟩

private lemma test (a : V n) (h : ∀ i, b i i = 0) : Matrix.trace (D a * b) = 0 := by
  simp [D_eq, Matrix.trace, h]

private lemma Rises.test_star (hb : Rises v b) (a : V n) :
    Matrix.trace (D a * star b) = 0 :=
  test a (fun i => by rw [Matrix.star_apply, hb i i le_rfl, star_zero])

lemma tied (hx : x ∈ t.J) (a : V n) :
    Matrix.trace (D a * x.1) = Matrix.trace (D (t.f a) * x.2) := by
  induction (hx : t.Tri x) with
  | pos h =>
    obtain ⟨l, r⟩ := positive h
    rw [test _ (fun i => l i i le_rfl), test _ (fun i => r i i le_rfl)]
  | neg h =>
    exact ((positive h).1.test_star a).trans ((positive h).2.test_star _).symm
  | cartan _ => simp [Twin.h, trace_D]
  | add _ _ ih jh => simp [mul_add, ih, jh]
  | smul _ _ ih => simp [ih]
end

lemma tie_diag {a b : V n} (h : (D a, D b) ∈ t.J) : t.f a = b := by
  apply ext_inner_left ℝ
  intro z
  obtain ⟨z, rfl⟩ := t.f.surjective z
  rw [t.f.inner_map_map, ← Complex.ofReal_inj, ← trace_D, ← trace_D]
  exact tied h z

lemma projected (hx : x ∈ t.J) : x.1 ∈ m.L ∧ x.2 ∈ r.L := by
  have pos {y} (hy : t.Pos y) : y.1 ∈ m.L ∧ y.2 ∈ r.L := by
    induction hy with
    | simple hr => exact ⟨(eb hr.1.1).mem, (eb (simple₂ hr).1.1).mem⟩
    | zero => exact ⟨m.L.zero_mem, r.L.zero_mem⟩
    | add _ _ ih jh => exact ⟨m.L.add_mem ih.1 jh.1, r.L.add_mem ih.2 jh.2⟩
    | smul _ _ ih => exact ⟨m.L.smul_mem _ ih.1, r.L.smul_mem _ ih.2⟩
    | br _ _ ih jh => exact ⟨m.br ih.1 jh.1, r.br ih.2 jh.2⟩
  induction (hx : t.Tri x) with
  | pos h => exact pos h
  | neg h => exact ⟨m.Lstar (pos h).1, r.Lstar (pos h).2⟩
  | cartan ha => exact ⟨m.D_mem.mpr ha, r.D_mem.mpr ((t.plane _).mpr ha)⟩
  | add _ _ ih jh => exact ⟨m.L.add_mem ih.1 jh.1, r.L.add_mem ih.2 jh.2⟩
  | smul _ _ ih => exact ⟨m.L.smul_mem _ ih.1, r.L.smul_mem _ ih.2⟩

lemma regular_pair (hx : x ∈ t.J) (hc : ∀ a ∈ E, Commute (t.h a) x) :
    x.1.IsDiag ∧ x.2.IsDiag := by
  obtain ⟨l, r'⟩ := projected hx
  refine ⟨m.regular l (fun a ha => congrArg Prod.fst (hc a ha).eq), r.regular r' ?_⟩
  intro a ha
  obtain ⟨a, rfl⟩ := t.f.surjective a
  exact congrArg Prod.snd (hc a ((t.plane a).mp ha)).eq

lemma Jsk {x : PairM n} (hx : x ∈ t.J) : sk x ∈ t.J :=
  t.J.smul_mem _ (t.J.sub_mem hx (Jstar hx))

variable (t)

lemma hmem (ha : a ∈ E) : t.h a ∈ t.J := Tri.cartan ha

lemma vecmem (hr : m.Simple t.v α) : t.rootVec α ∈ t.J := Tri.pos (.simple hr)

lemma fst_surj {z} (hz : z ∈ m.L) (sz : Skew z) : ∃ x ∈ t.J, Skew x ∧ x.1 = z := by
  have le : m.L ≤ t.J.map (LinearMap.fst ℂ _ _) := by
    apply generate t.regular
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, Jstar hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨_, Jbr hx hy, rfl⟩
    · exact fun _ ha => ⟨_, t.hmem ha, rfl⟩
    · exact fun _ hr => ⟨_, t.vecmem hr, rfl⟩
  obtain ⟨x, hx, rfl⟩ := le hz
  exact ⟨_, Jsk hx, skew_sk x, sz.sk_eq⟩

lemma snd_surj {z} (hz : z ∈ r.L) (sz : Skew z) : ∃ x ∈ t.J, Skew x ∧ x.2 = z := by
  have le : r.L ≤ t.J.map (LinearMap.snd ℂ _ _) := by
    apply generate (t.regular.map t.f t.roots)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, Jstar hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨_, Jbr hx hy, rfl⟩
    · intro a ha
      obtain ⟨a, rfl⟩ := t.f.surjective a
      exact ⟨_, t.hmem ((t.plane a).mp ha), rfl⟩
    · intro α hr
      obtain ⟨α, rfl⟩ := t.f.surjective α
      exact ⟨_, t.vecmem ((simple_map t.f t.roots).mp hr), rfl⟩
  obtain ⟨x, hx, rfl⟩ := le hz
  exact ⟨_, Jsk hx, skew_sk x, sz.sk_eq⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Twin

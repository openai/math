module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Embedding

/-!
# Shape of a matrix marking
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open H2 _root_.Filter Filter CategoryTheory MonoidalCategory
open BSD.P2 (Level)
open Mat

variable {R : Rig} {F : Level}

lemma common_lead {s : Speed} {r} {M N : Family F r} (h : Eligible s M)
    (k : Eligible s N) : ∃ a t, 0 < t ∧ Lead s a M t ∧ Lead s a N t := by
  obtain ⟨a,t,_,ht,ha⟩ := h.exists_lead
  obtain ⟨b,u,_,hu,hb⟩ := k.exists_lead
  refine ⟨a*b,t+u,add_pos ht hu, eventually_and.mp ?_⟩
  filter_upwards [ha,hb] with n ha hb
  have eq : ∃ k : ℕ, (a*b) n = 2^k := by
    obtain ⟨i,hi⟩ := ha.1
    obtain ⟨j,hj⟩ := hb.1
    exact ⟨i+j, by simp [hi,hj,pow_add]⟩
  refine ⟨⟨eq,?_⟩,⟨eq,?_⟩⟩
  all_goals
    intro v
    obtain ⟨al,am,ar⟩ := ha.2 v
    obtain ⟨bl,bm,br⟩ := hb.2 v
    rw [Pi.mul_apply,map_mul,radial_add]
    refine ⟨one_le_mul_of_one_le_of_one_le al bl,
      mul_le_mul am bm (by linarith) (radial_pos _ _).le, ?_⟩
  · exact fun i j => (ar i j).trans (le_mul_of_one_le_right (by linarith) bl)
  · exact fun i j => (br i j).trans (le_mul_of_one_le_left (by linarith) al)

structure Spine (R : Rig) where
  A : Rate → R
  B : Rate → R
  C : Rate → R
  bare (r) : cnt (A r) = 1
  double (r) : SumFrame (A r) (A r) (B r)
  triple (r) : SumFrame (B r) (A r) (C r)
  unit : A 1 ≅ 𝟙_ R.Ob

structure Row3 where
  a : ℤ
  b : ℤ
  c : ℤ

/-- Value on the column (-M,-N,I). -/
def Row3.val (p : Row3) {r} (M N : Family F r) :=
  p.a • (-M) + p.b • (-N) + p.c • (1 : Family F r)

def Entails (s : Speed) {r} (M N : Family F r) (p q : Row3) (L : Family F r) : Prop :=
  ∀ᶠ n in s.u.toFilter, p.val M N n = -(L n * q.val M N n)

namespace Spine

variable (s : Spine R)

@[simp] lemma cnt_b (r) : cnt (s.B r) = 2 := by rw [(s.double r).cnt_eq,s.bare]
@[simp] lemma cnt_c (r) : cnt (s.C r) = 3 := by rw [(s.triple r).cnt_eq,s.bare,s.cnt_b]

def row (r) (p : Row3) : s.C r ⟶ s.A r :=
  p.a • ((s.triple r).fst ≫ (s.double r).fst) +
  p.b • ((s.triple r).fst ≫ (s.double r).snd) +
  p.c • (s.triple r).snd

def rows (r) (p q : Row3) : s.C r ⟶ s.B r :=
  (s.row r p ≫ (s.double r).inl) + (s.row r q ≫ (s.double r).inr)

def spacer (r) : s.A r ⊗ s.A 1 ≅ s.A r :=
  whiskerLeftIso _ s.unit ≪≫ ρ_ _

def cylinder (r) : s.A r ⊗ s.B 1 ≅ s.B r :=
  ((s.double 1).left _).mapIso (s.double r) (s.spacer r) (s.spacer r)

variable {R' : Rig} (f : R.Ob ⥤ R'.Ob) [f.Additive] [f.Braided]
  (hf : ∀ A, cnt (f.obj A) = cnt A)

open Functor.Monoidal

@[instance_reducible] def map : Spine R' where
  A r := f.obj (s.A r)
  B r := f.obj (s.B r)
  C r := f.obj (s.C r)
  bare r := (hf _).trans (s.bare r)
  double r := (s.double r).image f
  triple r := (s.triple r).image f
  unit := f.mapIso s.unit ≪≫ (εIso f).symm

lemma row_map (r) (p) :
    (s.map f hf).row r p = f.map (s.row r p) := by
  simp only [row, f.map_zsmul, f.map_comp, f.map_add]; rfl

lemma rows_map (r) (p q) :
    (s.map f hf).rows r p q = f.map (s.rows r p q) := by
  rw [rows, row_map, row_map, rows, f.map_add, f.map_comp, f.map_comp]
  rfl

lemma spacer_map (r) :
    (s.map f hf).spacer r = μIso f _ _ ≪≫ f.mapIso (s.spacer r) := by
  ext
  simp [spacer, map]

lemma cylinder_map (r) :
    (s.map f hf).cylinder r = μIso f _ _ ≪≫ f.mapIso (s.cylinder r) := by
  rw [cylinder,cylinder,spacer_map, ← SumFrame.image_mapIso,
    ← (s.double 1).left_μIso f (s.A r), SumFrame.mapIso_trans]
  rfl

end Spine

/-- A graph indicator scaled to breadth b. In particular, when b=1,
the moment identity is the criterion to be an indicator. -/
structure Over {X : Raw R} {A B C : R} (s : SumFrame A B C)
    (b : ℝ) (z : X.pt C) : Prop where
  inter : z ⊓ s⟬shift b 0, 0⟭ = 0
  union : z ⊔ s⟬shift b 0, 0⟭ = shift b 0
  moment : dist 0 z ^ 2 = b * vol z

lemma Over.nonneg {X : Raw R} {A B C : R} {s : SumFrame A B C} {b : ℝ} {z : X.pt C}
    (h : Over s b z) : 0 ≤ z := h.inter ▸ inf_le_left

lemma Over.le {X : Raw R} {A B C : R} {s : SumFrame A B C} {b : ℝ} {z : X.pt C}
    (h : Over s b z) : z ≤ shift b 0 := h.union ▸ le_sup_left

/-- Matrix marking at one speed ratio `b`. Right orientations:
binary graphs of -M, high column on the right; simultaneous ternary
graphs of -M and -N. Thus on the primal side, row graphs `Mᵀ` and
`[Mᵀ | Nᵀ]`. -/
structure Mark (vs : Set (FPlace F)) (S : System (places F) R)
    (h : ∀ {a : R}, S.gen.pt a → WithTop ℝ) (b : ℝ) extends Spine R where
  speed : Speed
  graph {r} : Family F r → S.gen.pt (B r)
  pair {r} : Family F r → Family F r → S.gen.pt (C r)
  over_graph {r} {M : Family F r} : Eligible speed M → Over (double r) b (graph M)
  over_pair {r} {M N : Family F r} :
    Eligible speed M → Eligible speed N → Over (triple r) b (pair M N)
  carry {r} {M N L : Family F r} {p q} :
    Eligible speed M → Eligible speed N → Eligible speed L →
    Entails speed M N p q L →
    Raw.Carry (pair M N) (toSpine.rows r p q) (graph L)
  scalar (r) {a} : Tag speed a →
    graph (times r a) = toSpine.cylinder r ◃ (0 ⊗ₛ graph (times 1 a))
  calibration {v} (hv : v ∈ vs) {a t w} :
    Tag speed a → Deep speed a v w → 0 < t → t < w →
    S.R v (CAT.scale t (graph (times 1 a))) = (double 1)⟬0, shift (b*t) 0⟭
  price_graph {r} {M : Family F r} {a w} :
    Eligible speed M → 0 < w → Lead speed a M w →
    h (graph M) ≤ ↑(b^2 * w / 2 : ℝ)
  price_pair {r} {M N : Family F r} {a w} :
    Eligible speed M → Eligible speed N → 0 < w →
    Lead speed a M w → Lead speed a N w →
    h (pair M N) ≤ ↑(b^2 * w / 3 : ℝ)

/-- Markings at all positive speeds on all families.
The multiplicity of speeds ensures compatibility with scaling. -/
def Markable (vs : Set (FPlace F)) (S : System (places F) R)
    (h : ∀ {a : R}, S.gen.pt a → WithTop ℝ) : Prop :=
  ∀ ⦃b : ℝ⦄, 0 < b → Nonempty (Mark vs S h b)

section Raw

variable {A B C : R} {s : SumFrame A B C} {b : ℝ}
  {X : Raw R} {z : X.pt C}

lemma over_iff : Over s b z ↔
    z ⊓ s⟬shift b 0, 0⟭ = 0 ∧ z ⊔ s⟬shift b 0, 0⟭ = shift b 0 ∧
    dist 0 z ^ 2 = b * vol z :=
  ⟨fun h => ⟨h.inter,h.union,h.moment⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma over_map {R' : Rig} {Y : Raw R'} {f : R.Ob ⥤ R'.Ob} [f.Additive] [f.Braided]
    {c : ℝ} (e : X.Embedding Y f c) :
    Over (s.image f) (c*b) (e.map z) ↔ Over s b z := by
  rw [over_iff, over_iff,
    ← e.map_inj (z ⊓ _) 0, ← e.map_inj (z ⊔ _) _,
    ← mul_right_inj' (pow_ne_zero 2 e.pos.ne') (b := dist 0 z ^ 2)]
  simp only [e.map_zero, e.map_sup, e.map_inf, e.map_blk, e.map_shift,
    e.vol_map, e.norm_map, mul_pow]
  rw [show c*b*(c*vol z) = c^2*(b*vol z) by ring]

end Raw

variable {S : System (places F) R} {vs : Set (FPlace F)}
  {h : ∀ {a : R}, S.gen.pt a → WithTop ℝ} {b : ℝ}

lemma Mark.finite_graph (m : Mark vs S h b)
    {r} {M : Family F r} (hM : Eligible m.speed M) : h (m.graph M) < ⊤ := by
  obtain ⟨_,_,_,ht,ea⟩ := hM.exists_lead
  exact (m.price_graph hM ht ea).trans_lt (WithTop.coe_lt_top _)

lemma Mark.finite_pair (m : Mark vs S h b)
    {r} {M N : Family F r} (hM : Eligible m.speed M) (hN : Eligible m.speed N) :
    h (m.pair M N) < ⊤ := by
  obtain ⟨_,_,ht,ea,eb⟩ := common_lead hM hN
  exact (m.price_pair hM hN ht ea eb).trans_lt (WithTop.coe_lt_top _)

section Map

variable {R' : Rig} {T : System (places F) R'}
  {k : ∀ {a : R'}, T.gen.pt a → WithTop ℝ}
  {c : ℝ} (e : S.Embedding T c)
  (cost : ∀ {A} (x : S.gen.pt A) (d : ℝ), h x ≤ ↑d →
    k (e.gen.map x) ≤ ↑(c^2*d : ℝ))
include cost

lemma Markable.map (hs : Markable vs S h) : Markable vs T k := by
  intro y hy
  obtain ⟨b,hb,rfl⟩ : ∃ b > (0:ℝ), y = c*b :=
    ⟨_,div_pos hy e.gen.pos,(mul_div_cancel₀ _ e.gen.pos.ne').symm⟩
  obtain ⟨m⟩ := hs hb
  exact ⟨{
    toSpine := m.toSpine.map e.F e.cnt_obj
    speed := m.speed
    graph M := e.gen.map (m.graph M)
    pair M N := e.gen.map (m.pair M N)
    over_graph hM := (over_map _).mpr (m.over_graph hM)
    over_pair hM hN := (over_map _).mpr (m.over_pair hM hN)
    carry hM hN hL ent := by
      rw [Spine.rows_map]
      exact (m.carry hM hN hL ent).map _ _ e.gen.map_act e.gen.map_blk
    scalar r a := by
      intro ha
      -- rewrite left only
      nth_rw 1 [m.scalar r ha]
      rw [e.gen.map_act,e.gen.map_ten,e.gen.map_zero,Spine.cylinder_map,Device.act_trans]
    calibration hv _ _ _ ha d p q := by
      rw [← e.gen.map_scale, ← e.map_R, m.calibration hv ha d p q, mul_assoc]
      simp
      rfl
    price_graph hM hp ea :=
      (cost _ _ (m.price_graph hM hp ea)).trans_eq (by congr 1; ring)
    price_pair hM hN hp ea eb :=
      (cost _ _ (m.price_pair hM hN hp ea eb)).trans_eq (by congr 1; ring)
  }⟩

end Map

lemma Markable.of_subset {ws : Set (FPlace F)} (hvw : ws ⊆ vs) (hs : Markable vs S h) :
    Markable ws S h := by
  intro b hb
  obtain ⟨m⟩ := hs hb
  exact ⟨{ m with calibration := fun {_} hv => @m.calibration _ (hvw hv) }⟩

/-- If the generic part covers all finite-height points,
the markings pull back too. -/
lemma Markable.reflect {T : System (places F) R} {k : ∀ {A}, T.gen.pt A → WithTop ℝ}
    (g : S.gen.Embedding T.gen (𝟭 _) 1)
    (f : ∀ v, (S.loc v).Embedding (T.loc v) (𝟭 _) 1)
    (nat : ∀ {A} v (x : S.gen.pt A), (f v).map (S.R v x) = T.R v (g.map x))
    (cost : ∀ {A} (x : S.gen.pt A), h x ≤ k (g.map x))
    (cover : ∀ {A} (y : T.gen.pt A), k y < ⊤ → ∃ x : S.gen.pt A, g.map x = y)
    (ht : Markable vs T k) : Markable vs S h := by
  classical
  have e {A} (y : T.gen.pt A) : ∃ x : S.gen.pt A, k y < ⊤ → g.map x = y :=
    Classical.byCases (fun hy => (cover y hy).imp fun _ e _ => e)
      (fun hy => ⟨0, fun h => (hy h).elim⟩)
  choose r hr using @e
  intro b hb
  obtain ⟨m⟩ := ht hb
  have g_eq {a} {M : Family F a} (hM : Eligible m.speed M) :
      g.map (r (m.graph M)) = m.graph M := hr _ (m.finite_graph hM)

  have p_eq {a} {M N : Family F a} (hM : Eligible m.speed M) (hN : Eligible m.speed N) :
      g.map (r (m.pair M N)) = m.pair M N := hr _ (m.finite_pair hM hN)
  exact ⟨{
    toSpine := m.toSpine
    speed := m.speed
    graph M := r (m.graph M)
    pair M N := r (m.pair M N)
    over_graph hM := by rw [← over_map g, g_eq hM, one_mul]; exact m.over_graph hM
    over_pair hM hN := by rw [← over_map g, p_eq hM hN, one_mul]; exact m.over_pair hM hN
    carry hM hN hL ent := by
      apply (Raw.carry_map_iff _ g.map g.map_act g.map_blk
        (fun _ _ _ => (g.map_inj _ _).mp)).mp
      rw [g_eq hL, p_eq hM hN]
      exact m.carry hM hN hL ent
    scalar r a ha := by
      rw [← g.map_inj, g_eq (ha.times _), m.scalar r ha, g.map_act, g.map_ten,
        g.map_zero, g_eq ha]
      exact congrArg (T.gen.act (m.cylinder r))
        (T.gen.act_refl (0 ⊗ₛ m.graph (times 1 a))).symm
    calibration {v} hv _ _ _ ha d p q := by
      rw [← (f v).map_inj, nat, g.map_scale, g_eq ha,
        (f v).map_blk, (f v).map_shift, (f v).map_zero, one_mul]
      exact m.calibration hv ha d p q
    price_graph hM ht ea := (cost _).trans (by rw [g_eq hM]; exact m.price_graph hM ht ea)
    price_pair hM hN ht ea eb :=
      (cost _).trans (by rw [p_eq hM hN]; exact m.price_pair hM hN ht ea eb)
  }⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

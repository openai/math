module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Spot

/-!
# Applying registry equations inside a pair stage

Use any pair of wires with the given charges (pair may be a small
window of a larger box with arbitrarily many axes and passive costs).
The registry rules give column injectivity, and turn any triggered
championship into a hit everywhere on the wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Script Registry ED Pad Poles

variable {P V R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [CommRing R] [Algebra K0 R] [Division] [TorsionData]

structure Pod (s : Setup P V) (E : Point) [Module E.R R]
    (I : Set ℕ) (r : Token P V → R) : Prop where
  stone : E.Stone R
  equiv (t) : E.Equivar (r t * ·)
  rules : Rules s I r
  rows : Rows I r

def Seated (s : Setup P V) (r : Token P V → R) (e : Bool ↪ ℕ)
    (W : (Bool → P) → AddSubgroup R) : Prop :=
  ∀ t p, Registry.charge s.h t = seat e p → ∀ q, ∀ x ∈ W q, r t * x ∈ W (p + q)

namespace Pod

variable (s : Setup P V) (r : Token P V → R) (e : Bool ↪ ℕ)
variable (W : (Bool → P) → AddSubgroup R)

def puppet : Puppet P R V where
  W := W
  h := s.h
  coeff i := theta r (e i)

omit [Module ℝ P] [Poles P] [Algebra K0 R] in
private lemma puppet_token (i : Bool) (o : Option (Lens V)) :
    (puppet s r e W).token i o = factor r (e i) o := by
  cases o <;> rfl

section
omit [Division] [TorsionData]
private lemma d_seat (q : Bool → ℝ × ℝ) :
    doublet (P := P) e q = seat e (fun i => box (q i)) := by
  simp only [doublet, ← seat_single, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma d_inv (c : Champ P V) :
    Registry.charge s.h (.inv e c) = seat e (-(fun i => (point (c.t i) : P))) := by
  rw [Registry.charge, d_seat]
  congr 1
  funext i
  simp [invFee, ← map_neg, point_eq]

private lemma d_plus (b : Block P V) :
    Pi.single b.axis (offset b.p) + (fun i => box (zFee s.h b i)) =
      b.pole - b.col.elim 0 (Spike.charge s.h b.axis) := by
  funext i
  rcases b with ⟨a, p, w, _|l⟩ <;> by_cases h : i = a <;>
    simp [Block.pole, zFee, tax, Spike.charge, h, ← strip_eq]
  rw [← add_sub_assoc, offset_add_strip]

end

variable {s r e W} {E : Point} [Module E.R R] {I : Set ℕ} {f : ℝ}

private lemma hits (h : Pod s E I r) (he : ∀ i, e i ∈ I) (hs : Seated s r e W)
    (c : Champ P V) (hc : s.Triggered e c) :
    (puppet s r e W).layout.Hit c := by
  have hd := h.rules.solve he hc
  refine Puppet.hit _ c (fun k => r (.x e c k)) (r (.inv e c)) hd.eqn hd.inv
    (hs _ _ (d_inv ..)) ?_
  intro a b
  refine ⟨r (.move (e b.axis) b.p) * r (.z e c a), ?_, ?_⟩
  · intro q x hx
    change _ ∈ W (b.pole - b.col.elim 0 (Spike.charge s.h b.axis) + q)
    rw [mul_assoc, ← d_plus, add_assoc]
    apply hs _ _ (by rw [Registry.charge, seat_single])
    apply hs _ _ (by rw [Registry.charge, d_seat]) _ _ hx
  · intro j
    rw [puppet_token, hd.block, mul_comm _ (factor ..), mul_assoc]

private lemma soft (h : Pod s E I r) : Soft E K0 R where
  stone := h.stone
  smul k m x := by
    simp only [Algebra.smul_def, ← h.rules.scalar]
    exact (h.equiv _ _ _).symm

variable [IsOrderedAddMonoid P]

private lemma basic (h : Pod s E I r) (he : ∀ i, e i ∈ I) (hw : Half E W f) :
    (puppet s r e W).Basic E f where
  nonneg := hw.nonneg
  compact := hw.compact
  size := hw.size
  meet p q := by
    have : (embed (p ⊓ q) : Bool → P) = embed p ⊓ embed q := funext fun _ => box_inf _ _
    rw [this]
    exact hw.meet _ _
  pad p _ _ h' := hw.mono (fun _ => add_le_add le_rfl (strip_mono h'))
  equiv i _ _ m x := funext fun _ => h.equiv _ m x
  inj i l hl := by
    intro x y heq
    obtain ⟨a, ha⟩ := h.rows _ (he i) _ hl
    rw [← one_mul x, ← one_mul y, ← ha, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_right_comm _ _ x, mul_right_comm _ _ y]
    exact congrArg (· * a j) (congrFun heq (.inl j))

theorem unary (h : Pod s E I r) (he : ∀ i, e i ∈ I)
    (hr : s.env.Resonant s.h) (hw : Half E W f) (hs : Seated s r e W)
    {i p q} (hp : Layout.Unary i p) (hq : Layout.Unary i q) :
    W (p ⊓ q) = W p ⊓ W q :=
  Board.Resonant.unary (F := puppet s r e W)
    (hr e) h.soft (h.basic he hw) (h.hits he hs) hp hq

variable {A D : Type} [AddCommGroup A] [Module ℝ A] [Preorder A]
variable {j : A → P} {H : A} {c : Catalog D A} {μ : Catalog.MixedRate D V}

theorem realized (h : Pod s E I r) (he : ∀ i, e i ∈ I)
    (hr : s.env.Resonant s.h) (hw : Catalog.Plate E W f) (hs : Seated s r e W)
    (api : PagesAPI)
    (hg : s.env.Genuine c μ j)
    (hj : ∀ a t, j (a + t • H) = j a + Poles.strip t)
    {m : ℕ → V → Mark R}
    (hm : ∀ i v d f, (m i v).eval d f = r (.eval i v d f)) :
    c.Realized μ E H s.h (m ∘ e) (fun p => W (j ∘ p)) f := by
  have mono : Monotone W := fun p q hpq =>
    inf_eq_left.mp (by rw [← hw.meet, inf_eq_left.mpr hpq])
  have hf : Half E W f := ⟨hw.nonneg, mono, fun _ _ => hw.meet .., hw.compact, hw.size⟩
  refine Board.Resonant.realized (F := puppet s r e W)
    (hr e) (hg e) api h.soft (h.basic he hf) ?_ (h.hits he hs) hj
    (fun i l _ => funext fun _ => hm ..)
  refine ⟨hw.meet, ?_⟩
  intro i l _ k p z hz
  rw [add_comm]
  apply hs (.eval (e i) l.v l.width (l.theta k)) (Spike.charge s.h i l) _ _ _ hz
  rw [Registry.charge, Spike.charge, seat_single]
  rfl

end Pod

theorem seal_of_upgrade [IsOrderedAddMonoid P] [AddCommGroup V]
    {s : Setup P V} (api : PagesAPI) (hr : s.env.Resonant s.h)
    (hu : UpgradeTask s) : Seal s where
  upgrade := hu
  post {w} {X} := by
    intro _ _ _ _ _ _ _ _ _ hj hg hx e W f hw act
    obtain ⟨r, stamps, rules, rows, eval⟩ := hx
    have h : Pod s X.E Set.univ r := {
      stone := X.B.stone X.E
      rules := rules
      rows := rows
      equiv t m x := by
        dsimp only
        rw [Spectrum.Resonates.equiv_mul X.B.toSpectrum m, (stamps t).2.1] }
    apply h.realized (fun _ => Set.mem_univ _) hr hw _ api hg hj eval
    intro t p hp q
    exact act _ _ _ ⟨hp ▸ (stamps t).2.2, (stamps t).1⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike

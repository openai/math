module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Dew

/-!
# Detector entropy tends to zero
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

open scoped _root_.Topology

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)}
  {D : Day K E} {M : Mallet T L D.scalar}
  {q : Floor K} {S : Finset (Place ℚ)} {k r C : ℝ}
  {x y : ℕ} {d : Paint K} {c : ℝ}

  {b : Boom K} {G : ℝ}

lemma ker_pre (E : Point) {A B C : Type} [AddCommGroup A] [Module E.R A]
    [AddCommGroup B] [Module E.R B] [AddCommGroup C] [Module E.R C]
    (f : A →ₗ[E.R] B) (g : B →ₗ[E.R] C) (h : Injective f) :
    E.length (g.comp f).ker ≤ E.length g.ker := by
  refine E.length_le_of_injective
    (f.restrict (p:=(g.comp f).ker) (q:=g.ker) fun _ z => z) ?_
  exact fun _ _ e => Subtype.ext (h (congr_arg Subtype.val e))

namespace Focused
variable [Fact D.p.Prime] {g : Gauge K} {J : Set (Paint K)}
    (f : Focused g S x y q D c J d)
include f

lemma read :
    T.target.length (g.read (T:=T) S x y D c J d).ker ≤
      4 * E.length ((g.shoot S x y D c J d).f 1).ker :=
  (f.source.ker T f.target (g.reading S x y D c J d)).trans (mul_le_mul' le_rfl
    (ker_pre E _ ((g.shoot S x y D c J d).f 1) f.inject))

lemma cert (m : M.Valid q.P q.b) :
    T.target.length (g.cert S x y M J d).ker ≤
      4 * E.length ((D.step y g.δ (g.cuts x y J) (g.outD S y d) 1).f 1).ker := by
  refine (ker_pre T.target _ _ (m.inj f.forest f.universal)).trans ?_
  exact f.base.ker T f.target _

end Focused

lemma Clad.drip {p₀} {W : Warp E.R (Paint K)} {u} (w : Clad p₀ q u W)
    (str : Strums K) (sn : S.Nonempty) (rp : 0 < r)
    {m} {p : Space b q x y m d} (s : Star p G arc)
    (le : u ≤ m) (zero : u y = 0)
    {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∀ᶠ g in s.wink, ∀ V : Pole K, ∀ ⦃e⦄, e = d + mark y V →
      ∃ j : e ≤ e + toll K S y (r*g.δ),
        4 * loss E (W.F 1) (g.cuts x y (b.cuts x)) j ≤ ε := by
  rw [s.wink_mem]
  filter_upwards [self_mem_nhdsWithin, s.drip sn rp (w.woven 1) (str (w.weft _))
    (fun _ => w.finite (LoomTree.nil x).forest _ _ _) le zero pos] with δ n p
  exact Eventually.of_forall fun a V _ e =>
    ⟨le_add_of_nonneg_right (toll_nn _ (mul_nonneg rp.le (le_of_lt n))),(p a V e _).le⟩

lemma Dew.tiny [Fabric.ForestTheorem] (u : Dew D S k r) (w : Dawn D q k)
    (str : Strums K) (m : M.Valid q.P q.b) (sn : S.Nonempty) (rp : 0 < r) :
    Tiny M q S k := by
  intro b x y d c p
  let : Fact D.p.Prime := ⟨w.prime⟩
  filter_upwards [focused p str S w] with G foco s
  have glare := s.wink_vanish (.glare_exists arc_fan k p.nonneg)

  rw [ENNReal.tendsto_nhds_zero,ENNReal.tendsto_nhds_zero]
  constructor
  · intro ε pos
    filter_upwards [foco s,glare,(w.bulb x p.nonneg).drip str sn rp s le_rfl
      (hem_away p.ne.symm _) pos] with g f r dr
    obtain ⟨_,_,_,a⟩ := r
    obtain ⟨j,t⟩ := dr 0 (show d = _ by simp)
    exact f.read.trans ((mul_le_mul' le_rfl (u.shoot g a p.ne _ d j)).trans t)
  · intro ε pos
    filter_upwards [foco s,glare,w.base.drip str sn rp s
      (hem_nonneg _ (mul_nonneg w.pos.le p.nonneg)) rfl pos] with g f r dr
    obtain ⟨_,_,_,a⟩ := r
    obtain ⟨j,t⟩ := dr (coin K S g.δ) (show g.outD S y d = _ by rfl)
    exact (f.cert m).trans ((mul_le_mul' le_rfl (u.step a.pos y _ _ j)).trans t)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarsPath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Routes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Egress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize

/-!
# Proof of path-column theorem

Long labels at p; short at infinity. Use coding by transform
and slot shortening to obtain the output through Egress.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P3 P5.Lie Hol
open PathBand
variable {C : Context} {B : Bead C} {V : Primary} {p : Nat.Primes}
  {τ : ℕ} {F : Finset (Place ℚ)}

def Writes (V : Primary) (p : Nat.Primes) (rules : LabelRules V.obj.ι) : Prop :=
  ∀ {m} {x y x' y' : V.obj.ι → ℤ} {γ},
    rules.translate (p.val ^ m) γ x x' →
    rules.translate (p.val ^ m) γ y y' →
    ∀ l, ∑ k, (x-y) k • V.stamp p m γ.gal l k = ((x'-y') l : ZMod (p.val ^ m))

section
variable {n : ℕ}

namespace Trip
variable (s : B.Trip V n F)

abbrev trim := Voyage.cargo s.dyad s.v.trim
abbrev full := Voyage.cargo s.dyad s.v.full
abbrev lam (σ i j) := s.v.lamB σ j - s.v.lamA σ i

lemma writes {rules x k} (wr : Writes V p rules)
    (g : s.v.Good rules p x k F) (σ i j l) :
    V.Codes p (n^2) (s.lam σ i j) l ((s.v.full σ).label i j l) :=
  fun γ => wr (g.translateB σ j γ) (g.translateA σ i γ) l

def unitCost (p : Nat.Primes) (τ : ℕ) (σ i j) :=
  (B.enact (s.motion σ i j).val τ).toFinite p ≫
    ∑ l, s.lam σ i j l • B.beta V p l τ

def cost (p : Nat.Primes) (τ : ℕ) : (B.S τ).finite p ⟶ (B.L V τ).finite p :=
  ∑ σ, ∑ i, ∑ j, s.unitCost p τ σ i j

lemma posts {rules x k} (wr : Writes V p rules)
    (g : s.v.Good rules p x k F) :
    B.Posts V p τ (n^2) ((3:ℕ) • gate F) s.full (s.cost p τ) :=
  .sum (fun σ => .sum (fun i => .sum (fun j =>
    .single (s.motion σ i j) (s.admits σ i j) _ _ (s.writes wr g σ i j))))

end Trip

namespace Rig
variable (r : B.Rig V p τ) (w : B.Rail τ) (s : B.Trip V n F)
  (x : (B.S τ).rational ⟶ (B.L V τ).rational)

@[instance_reducible] def trial : (B.path V p τ).Trial where
  pieces := r.chunk s
  X := x.matrix

lemma atP : (r.trial s x).atP = (s.cost p τ).matrix := by
  unfold Trial.atP trial Trip.cost
  simp only [r.term, Raw.matrix_sum]
  have e (m : (B.S τ).finite p ⟶ (B.L V τ).finite p) (z : ℤ) :
      (z • m).matrix = z • m.matrix :=
    map_zsmul (AddMonoidHom.mk' Proj.Hom.matrix Proj.Hom.matrix_add) _ _
  simp_rw [Trip.unitCost, Proj.Hom.matrix_comp, Raw.matrix_sum,e]
  rfl

lemma atInf (l) : (r.trial s x).atInf l = (w.spine p).mix (s.trim l) := by
  unfold Trial.atInf trial Trip.trim Voyage.cargo Voyage.Colors.lot
  simp only [r.term, map_sum, Spine.mix_daub]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
  let φ := (s.v.trim σ).label i j l
  change B.thetaMat τ (φ.map Int.cast) = B.daylight w.small (φ.map Int.cast)
  rw [B.daylight_int]
  exact congrArg Proj.Hom.matrix (ScopeImpl.theta_int B φ w.small)

end Rig

end

variable {rules : LabelRules V.obj.ι} {k : ℕ} {y : V.obj.ι → ℤ}
  {I : Type} {n : I → ℕ}

lemma Rig.finale (r : B.Rig V p τ) (s : ∀ i, B.Trip V (n i) F)
    (wr : Writes V p rules)
    (sub : ∀ m γ x y x' y', rules.translate m γ x x' → rules.translate m γ y y' →
      rules.translate m γ (x-y) (x'-y'))
    (g : ∀ i, (s i).v.Good rules p y k F) (hn : ∀ i, Grown p (n i)) :
    ∃ t : I → (B.path V p τ).Trial, OnTrial rules y r.d k n t := by
  obtain ⟨_,w,_⟩ := (B.rail_at r.small).exists
  have short (l) : (w.spine p).Pace (fun i => pc (n i)) 3 (fun i => (s i).trim l) :=
    Voyage.trim_pace (fun _ => w.chill p (fun i => (s i).play) _) g l
  obtain ⟨x,h⟩ := w.egress (gate_pin _ _) (fun i => (s i).posts wr (g i)) short
    (fun i => w.trim_spill p (g i) (s i).play)
  refine ⟨fun i => r.trial (s i) (x i), r.on_chunk w s g sub hn,
    fun i => r.sum_term (s i), h.support,h.clear,h.tame,?_, fun l => ?_⟩
  · simp_rw [r.atP]
    exact h.finite
  · simp_rw [r.atInf w]
    exact (h.real l).tiny

open Filter

lemma ready (ht : Small τ) (wr : Writes V p rules) (routes : Routes rules)
    (sub : ∀ m γ x y x' y', rules.translate m γ x x' → rules.translate m γ y y' →
      rules.translate m γ (x-y) (x'-y')) :
    (B.path V p τ).Ready rules := by
  obtain ⟨r⟩ := B.rig V p ht
  refine ⟨B.scalarLaws V p ht, r.d,r.pos,fun v => ?_⟩
  filter_upwards [routes p v] with k hk
  obtain ⟨F,h⟩ := hk
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (Voyage.grown p))
  refine ⟨N,fun I n hn => ?_⟩
  choose v g using fun i => (hN (n i) (hn i)).1
  exact r.finale (fun i => ⟨v i,(g i).fee⟩) wr sub g fun i => (hN (n i) (hn i)).2

namespace ReadyImpl
open Common

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

lemma coded {m} {γ : ArchSector} {x x'}
    (h : M.Transform γ.gal (p.val ^ m) x x') (l) :
    ∑ k, x k • M.primary.stamp p m γ.gal l k = (x' l : ZMod (p.val ^ m)) := by
  rw [← h.act_red p]
  simp_rw [Matrix.mulVec, dotProduct,map_sum,map_mul,map_intCast]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul,mul_comm]; rfl

lemma writes : Writes M.primary p M.labelRules := by
  intro m x y x' y' γ ex ey l
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Int.cast_sub]
  exact congrArg₂ (· - ·) (coded M ex l) (coded M ey l)

end ReadyImpl

open Common

public theorem ReadyImpl.path_ready (B : Bead C)
    {Y : GS ℚ} [Y.IsSplitSemiAV] {a : BSD.Shape} (M : OneMotive Y a)
    (p : Nat.Primes) {τ} (h : τ = 1 ∨ τ = 2) :
    (B.path M.primary p τ).Ready M.labelRules :=
  ready h (ReadyImpl.writes M) M.routes (by
    intro m γ x y x' y' hx hy
    change M.Transform _ _ _ _ at hx hy ⊢
    constructor
    · rw [map_sub,map_sub,hx.1,hy.1]
    · rw [M.endpoint_sub,M.endpoint_sub,smul_sub,hx.2,hy.2])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

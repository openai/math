module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Pasture
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Mist
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.FineMesh
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.ScoreBase
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank

/-!
# Leading values on the Pasture
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open UpperHalfPlane ArithmeticGeometry.Langlands.Slot Peak Lab

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

namespace Pasture.Fresh

variable {l : S.Scope p} [HaveLocale] {X Y : Dial} {P : Pasture l X Y}
  {V : Set (Offset S.n F)}

open FieldSetup.Scope

/-! ## Early paid leading value -/

section

variable (fresh : P.Fresh V)
include fresh

lemma patterns (v : X.C.Obj) (w : l.Weight) (m : l.Mint w) :
    Pattern V P.d (fun k => P.bladeX v k w) ∧
    Pattern V P.d (fun k => P.bladeY v k w) := by
  unfold Pattern
  rw [← forall_and]
  intro Ω
  rw [← forall_and]
  intro pos
  obtain ⟨_,_,fit⟩ := fresh.fits v
  obtain ⟨_,_,s,_,d,_,f,x,y⟩ :=
    fit Ω pos w w m m _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (rough_gap w w Ω)
  exact ⟨⟨_,x,f.deg_X.trans d⟩,⟨_,y,f.deg_Y.trans d⟩⟩

lemma withinX (v : X.C.Obj) {w : l.Weight} (b : l.Bank w) :
    ContinuousWithinAt (P.x v) {w | l.Mint w} w :=
  (fresh.moneyX v _ b).mono (fun _ => Mint.bank)


lemma waftsY (v : X.C.Obj) (Ω : Puddle S) {w : l.Weight} (b : l.Bank w) :
    Ripple.Wafts (P.bladeY v Ω) w {w | l.Mint w} := by
  rintro a k z ⟨ha,t,mem,rfl⟩
  let g := P.parcel ⟨a,P.label,Ω⟩
  refine ⟨fun w => g.rate • P.y (t.tgt.ob v) w,rfl,?_,fun _ _ => ⟨ha,t,mem,rfl⟩⟩
  exact (continuousWithinAt_const (b := g.rate)).smul
    ((fresh.moneyY (t.tgt.ob v) _ b).mono (fun _ => Mint.bank))


lemma risesX (v : X.C.Obj) (Ω : Puddle S) (w : l.Weight)
    (pos : Thick V Ω) (b : l.Bank w) :
    (P.bladeX v Ω w).Rises P.d (P.x v w) := by
  apply rises_early pos (fun w m => (fresh.patterns v w m).1) (fresh.poolX v)
    (fresh.kindle v) _ b.dense (fresh.withinX _ b)
  rintro a k z ⟨ha,t,mem,rfl⟩
  let g := P.parcel ⟨a,P.label,Ω⟩
  exact ⟨fun w => g.rate • P.x (t.tgt.ob v) w,rfl,
    (continuousWithinAt_const (b := g.rate)).smul (fresh.withinX (t.tgt.ob v) b),
    fun _ _ => ⟨ha,t,mem,rfl⟩⟩

end

/-! ## Close fits -/

open Filter _root_.Topology

omit [HaveLocale] in
private lemma small (B m : ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ r > 0, 3 * r * B * m ≤ δ := by
  have c : Tendsto (fun r : ℝ => 3 * r * B * m) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun r : ℝ => 3 * r * B * m) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (ev.and (c.eventually (ge_mem_nhds pos))).exists


lemma pay (fresh : P.Fresh V) (v : X.C.Obj) {Ω : Puddle S}
    {w : l.Weight} {f : Offset S.n F → l.Weight}
    (wet : Thick V Ω)
    (ct : ContinuousOn f (closure (Ω : Set _)))
    (send : ∀ x ∈ Ω, ∀ d, (f x).val d = w.val (l.geometry.shift d x))
    (δ : ℝ) (pos : 0 < δ) :
    ∃ r > 0,
      ∀ᶠ p : Finpartition Ω in atBot,
        ∀ k ∈ drops p, ∀ x ∈ k,
        ∀ u, l.Mint u → ∀ a, l.Mint a → dist u (f x) < r → dist a w < r →
          ∃ q, (P.bladeY v k a).Fits q ∧ dist (ev q 0 0) (P.x v u) ≤ δ := by
  obtain ⟨B,nn,fit⟩ := fresh.fits v
  obtain ⟨d,spin⟩ := fresh.spins
  obtain ⟨r,rpos,b⟩ := small B ((X.price I).mass v) pos
  refine ⟨r,rpos,?_⟩
  filter_upwards [fine_gap ct send rpos] with p hp k hk x hx u mu a ma ux aw
  have kp := (mem_drops.mp hk).1
  have pos := wet.drop hk
  obtain ⟨K,_,s,ok,_,hin,cal,bx,by'⟩ :=
    fit k pos u a mu ma (3*r) (by positivity) (hp k kp x hx u a ux aw)
  have zero := (fresh.kindle v u mu).origin (fresh.patterns v u mu).1
    (fresh.poolX v u mu) pos bx
  refine ⟨_,by',?_⟩
  rw [← zero, dist_comm, dist_eq_norm]
  exact (balance_zero (by positivity) ok cal spin hin).trans b

/-! ## Late leading value -/

lemma risesY (fresh : P.Fresh V) (v : X.C.Obj) (Ω : Puddle S) (w u : l.Weight)
    (sub : (Ω : Set (Offset S.n F)) ⊆ V)
    (avg : l.Avg Ω w u) :
    (P.bladeY v Ω w).Rises P.d (P.x v u) := by
  obtain ⟨bw,bu,f,ct,mem,send,m⟩ := avg
  have val : Mean Ω (P.x v ∘ f) (P.x v u) := by
    obtain ⟨L,e⟩ := fresh.linearX v
    rw [e bu]
    obtain ⟨pos,t⟩ := m.send (L.restrictScalars ℝ) convexBank mem
      (((fresh.moneyX v).congr e.symm) u bu)
    refine ⟨pos, t.congr (fun p => congrArg (row pos p).read (funext fun i => ?_))⟩
    have h := (row_ok pos p i).2.2
    exact (e (mem _ (h.1 h.2))).symm
  have pos : Thick V Ω := ⟨m.pos,sub⟩
  exact rises_late pos (fun w m => (fresh.patterns v w m).2)
    (fresh.poolY v) (fresh.waftsY v Ω bw) bw.dense val
    (fun x hx => ⟨(mem x hx).dense,fresh.withinX _ (mem x hx)⟩)
    (fresh.pay v pos ct send)

end Pasture.Fresh

theorem spritzer : SpritzerAPI where
  green h := ⟨h.risesX,h.risesY⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

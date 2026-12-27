module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Interpolation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.VertexLift.VertexLift

/-!
# Pointwise Kummer conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

variable {P Q : p.Point i} {x y : ProbeField q}
  {m : ℕ} {a b : L}

/-- Existence of rooted value in the point field over K
(modeled via invariants). -/
def Sound (K : Subfield (ProbeField q)) (P : p.Point i) (m : ℕ) (a : L) : Prop :=
  ∃ x, Captured K P x ∧ x^m = P a

namespace Sound

lemma mono (hs : Sound K P m a) (le : K ≤ K') : Sound K' P m a :=
  let ⟨_,c,e⟩ := hs
  ⟨_,c.mono le,e⟩

lemma link (hs : Sound K P m a) (l : Link K P Q) : Sound K Q m a := by
  obtain ⟨h,hh,ch⟩ := l
  obtain ⟨x,c,e⟩ := hs
  refine ⟨_,c.map (fun y hy => ?_) ch,?_⟩
  · exact (hh y hy).symm ▸ hy
  · rw [← map_pow,e,ch]

lemma mul (hs : Sound K P m a) (t : Sound K P m b) : Sound K P m (a*b) := by
  obtain ⟨x,c,e⟩ := hs
  obtain ⟨y,d,f⟩ := t
  exact ⟨_,c.mul d,by rw [mul_pow,e,f,map_mul]⟩

lemma rep {χ : Kum m L} (hs : Sound K P m a) (ha : χ.Rep a) (hb : χ.Rep b) :
    Sound K P m b := by
  obtain ⟨c,rfl⟩ := (hb.eq_iff ha).mp rfl
  exact mul ⟨_,Captured.pt c,(map_pow _ _ _).symm⟩ hs

end Sound

lemma torsion_cp (hm : 0 < m) (hx : x^m = 1) :
    ∃ c : Cp q, algebraMap _ _ c = x :=
  mem_range_algebraMap_algClosed (IsAlgebraic.of_pow hm (hx.symm ▸ isAlgebraic_one))

lemma torsion_fixed (hm : 0 < m) (hx : x^m = 1)
    (hh : ∀ c : ℂ, h (algebraMap _ _ c) = algebraMap _ _ c) :
    h x = x := by
  obtain ⟨c,rfl⟩ := torsion_cp hm hx
  rw [← to_arch q (ProbeField q),hh]

namespace Sound

lemma captured (hs : Sound K P m a) (hm : 0 < m) (hx : x^m = P a) :
    Captured K P x := by
  obtain ⟨y,c,e⟩ := hs
  intro h hh d
  by_cases hy : y = 0
  · have hx0 : x^m = 0 := by rw [hx,← e,hy,zero_pow hm.ne']
    rw [pow_eq_zero_iff hm.ne' |>.mp hx0,map_zero]
  have t : (x/y)^m = 1 := by rw [div_pow,hx,← e,div_self (pow_ne_zero _ hy)]
  have := torsion_fixed hm t d.arch
  rwa [map_div₀,c h hh d,div_left_inj' hy] at this

lemma over (hs : ∀ P : p.Point i, Sound K P m a) :
    ∃ u, Over K u ∧ ∀ P : p.Point i, (u P)^m = P a :=
  Over.choose (fun P x => x^m = P a) fun P =>
    let ⟨_,c,e⟩ := hs P
    ⟨_,c,fun g _ _ d => by rw [← map_pow,e,d]⟩

end Sound

lemma one_stays (hh : Steady K h) (r : Rigid K)
    (hy : IsIntegral K y) (hr : Red y 1) :
    Red (h y) 1 := by
  rw [Red.close_iff,← map_one h,← map_sub,
    hh.algebraic r (hy.sub isIntegral_one)]
  exact Red.close_iff.mp hr

lemma root_integral (le : F q ≤ K) (r : Rigid K)
    (hm : 0 < m) (e : y ^ m = P a) :
    IsIntegral K y :=
  IsIntegral.of_pow hm (e.symm ▸ (Captured.pt a).integral le r.modest)

/-- A near ratio has a captured root, useful even for comparing across covers. -/
lemma Captured.root (c : Captured K P x)
    (le : F q ≤ K) (r : Rigid K)
    (hm : ¬ q.val ∣ m) (hx : Red x 1) :
    ∃ y, Captured K P y ∧ y^m = x := by
  have h := tame_res (ProbeField q) hm
  obtain ⟨y,hy,e⟩ := Red.root (by rwa [one_pow] : Red x (1^m)) h one_ne_zero
  have i : IsIntegral K y := IsIntegral.of_pow (prime_pos hm) (e.symm ▸ c.integral le r.modest)
  exact ⟨_,fun _ g d => (one_stays g.steady r i hy).root_unique hy one_ne_zero h
    (by rw [← map_pow,e,c _ g d]),e⟩

lemma sound_close (le : F q ≤ K) (r : Rigid K)
    (hm : ¬ q.val ∣ m) (c : Captured K P x) (d : Captured K P y)
    (hy : y^m = x) (close : ‖P a - x‖ < ‖x‖) : Sound K P m a := by
  have hp := (norm_nonneg _).trans_lt close
  have hn := norm_pos_iff.mp hp
  have hx : Red (P a / x) 1 := by
    rwa [Red.close_iff,div_sub_one hn,norm_div,div_lt_one hp]
  obtain ⟨z,hz,e⟩ := ((Captured.pt _).div c).root le r hm hx
  exact ⟨_,hz.mul d, by rw [mul_pow,e,hy,div_mul_cancel₀ _ hn]⟩

lemma sound_silent {χ : Kum m L} (hm : ¬ q.val ∣ m)
    (ha : χ.Rep a) (silent : P.vert.Silent χ) : Sound (B q) P m a := by
  obtain ⟨b,h⟩ := (Widget.silent_iff hm ha).mp silent
  rw [Point.vert_apply,map_sub,Point.vert_apply] at h
  refine sound_close FB (rigidB q) hm (Captured.pt (b^m)) (Captured.pt b)
    (map_pow _ _ _).symm ?_
  rwa [NA.eq ((norm_sub_rev _ _).trans_lt h)]

/-! ### Normalized representatives -/

/-- Norm one on the vertices. -/
def Normal (_p : Projects s) (q : Nat.Primes) (a : L) : Prop :=
  ∀ v : Widget q L, v.Gauss s → v a = 1

/-- Residue one on the vertices. -/
def Near (_p : Projects s) (q : Nat.Primes) (a : L) : Prop :=
  ∀ v : Widget q L, v.Gauss s → v (a-1) < 1

lemma Near.normal (ha : p.Near q a) : p.Normal q a := by
  intro v hv
  rw [← v.norm_pt]
  exact (NA.eq (y := 1) (by rw [norm_one,← map_one v.pt,← map_sub,v.norm_pt]; exact ha _ hv)).trans norm_one

lemma Near.red (ha : p.Near q a) (P : p.Point i) : Red (P a) 1 := by
  rw [Red.close_iff,← map_one P,← map_sub]
  exact ha P.vert P.gauss_s

lemma Normal.norm (ha : p.Normal q a) (P : p.Point i) : ‖P a‖ = 1 :=
  ha P.vert P.gauss_s

lemma Normal.unit (ha : p.Normal q a) : IsUnit a :=
  p.unit_vertices q fun _ hv => (ha _ hv).symm ▸ one_pos

lemma normal_iff (i : Spot q) :
    p.Normal q a ↔ ∀ P : p.Point i, ‖P a‖ = 1 :=
  ⟨Normal.norm,fun h _ hv => by obtain ⟨P,rfl⟩ := p.at_vertex i hv; exact h P⟩

lemma near_iff (i : Spot q) :
    p.Near q a ↔ ∀ P : p.Point i, Red (P a) 1 := by
  refine ⟨Near.red,fun h _ hv => ?_⟩
  obtain ⟨P,rfl⟩ := p.at_vertex i hv
  rw [Point.vert_apply,map_sub,map_one]
  exact Red.close_iff.mp (h P)

omit [Algebra ℂ L] in
lemma same_rep {χ : Kum m L} (ha : χ.Rep a) {y : L} (h : IsUnit (y^m * a)) :
    χ.Rep (y^m * a) := by
  let hb := Kum.rep_unit m h.unit
  exact ((hb.eq_iff ha).mpr ⟨y,rfl⟩) ▸ hb

variable (p) (q)
include p

lemma weak_open (S : (v : Widget q L) → Set v.K)
    (o : ∀ v, v.Gauss s → IsOpen (S v)) (n : ∀ v, v.Gauss s → (S v).Nonempty) :
    ∃ b : L, ∀ v, v.Gauss s → v.pt b ∈ S v := by
  have e (v) (hv : Widget.Gauss v s) : ∃ a, v.pt a ∈ S v :=
    let ⟨_,h,a,he⟩ := v.dense.inter_open_nonempty _ (o v hv) (n v hv)
    ⟨a,he.symm ▸ h⟩
  choose A hA using e
  choose ε hε he using fun v hv => Metric.isOpen_iff.mp (o v hv) _ (hA v hv)
  obtain ⟨b,hb⟩ := p.weak A ε hε
  refine ⟨b,fun v hv => he v hv ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,← map_sub,v.norm_pt]
  exact hb _ hv

lemma exists_normal (hm : 0 < m) (χ : Kum m L) : ∃ a, χ.Rep a ∧ p.Normal q a := by
  obtain ⟨a,ha⟩ := χ.rep_exists
  let S (v : Widget q L) := {x : v.K | ‖x^m * v.pt a‖ = 1}
  have o (v) (_ : Widget.Gauss v s) : IsOpen (S v) := by
    have : IsOpen {x : v.K | ‖x‖ = 1} :=
      Metric.isOpen_iff.mpr fun x (hx : ‖x‖ = 1) =>
        ⟨_,hx.symm ▸ one_pos, fun _ hy => (NA.eq (by simpa [Metric.mem_ball,dist_eq_norm] using hy)).trans hx⟩
    exact this.preimage (show Continuous (fun x => x^m * v.pt a) by fun_prop)
  have n (v) (hv : Widget.Gauss v s) : (S v).Nonempty := by
    obtain ⟨c,hc⟩ := VertexLift.level p hv a
    obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hm
    refine ⟨(algebraMap _ _ (atPlace q d))⁻¹,?_⟩
    rw [_root_.Set.mem_ofPred_eq,inv_pow,← map_pow,← map_pow,norm_mul,norm_inv,norm_algebraMap',
      hc,v.norm_pt,inv_mul_cancel₀ (v.pos_unit ha.isUnit).ne']
  obtain ⟨y,e⟩ := p.weak_open q S o n
  have g : p.Normal q (y^m * a) := by
    intro v hv; rw [← v.norm_pt,map_mul,map_pow]
    exact e v hv
  exact ⟨_,same_rep ha g.unit,g⟩

lemma exists_near (χ : Kum m L) (hush : ∀ v : Widget q L, v.Gauss s → v.Silent χ) :
    ∃ a, χ.Rep a ∧ p.Near q a := by
  obtain ⟨a,ha⟩ := χ.rep_exists
  let S (v : Widget q L) := {x : v.K | ‖x^m * v.pt a - 1‖ < 1}
  have n (v) (hv : Widget.Gauss v s) : (S v).Nonempty := by
    obtain ⟨c,e⟩ := (v.silent_rep ha).mp (hush v hv)
    exact ⟨c⁻¹,by
      rw [_root_.Set.mem_ofPred_eq,inv_pow,e,inv_mul_cancel₀ (ha.isUnit.map v.pt).ne_zero]; simp⟩
  obtain ⟨y,e⟩ := p.weak_open q S (fun _ _ => isOpen_lt (by fun_prop) continuous_const) n
  have g : p.Near q (y^m * a) := by
    intro v hv; rw [← v.norm_pt,map_sub,map_mul,map_pow,map_one]
    exact e v hv
  exact ⟨_,same_rep ha g.normal.unit,g⟩

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

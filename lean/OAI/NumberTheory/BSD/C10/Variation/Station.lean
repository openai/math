module

public import OAI.NumberTheory.BSD.C10.Variation.Recovery
public import OAI.NumberTheory.BSD.C10.Match.CapEnds
import OAI.NumberTheory.BSD.C10.Match.Relay
import OAI.NumberTheory.BSD.Prob.Penalty.Congr
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Var

open Filter Set Topology HeckeWeil.AR Penalty QHerm
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

structure Station (ι : Type) (M T : Type*) where
  embed : T → M
  ρ : QHerm ι → T → ℝ
  v : QHerm ι → QCol ι → ℝ → Penalty T → ℝ

namespace Station

variable {ι : Type} [Fintype ι] {L M T : Type*}
    [RankLat L] [RankLat M] [Lattice T] [BoundedOrder T]
variable (a : ℝ) (G : QHerm ι) (m : QHerm ι → ℝ)
    (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (i : L → M) (Y : QHerm ι) (E : Degree M) (s : Station ι M T)

def canvas (K S : T) : Canvas M T :=
  ⟨s.embed, fun U => effective (s.ρ · U) Y, K, S⟩

/-- Shadow for a rank function on covariance space. -/
structure Shades (r : QHerm ι → ℝ) (Z : QHerm ι) (u : M) : Prop where
  reg : E.reg u
  read : r Z = len u
  rate : AtMost (fun t => (r (Z + t • Y) - r Z)/t) (𝓝[>] 0) (E.d u)

def Ordinary : Prop :=
  ∀ Z : QHerm ι, 0 ≤ Z →
    ∃ f : T → M, Monotone f ∧ ∀ U, f U ≤ s.embed U ∧
      Shades Y E (s.ρ · U) Z (f U)

/-- Rank of projected template. -/
def bill (x v : QCol ι) (b : ℝ) (p : Penalty T) (l : ℝ) (A C : T) (Z : QHerm ι) :=
  let h := s.v Z (x + Z.m * v) (b - a * Z.eval v)
  s.ρ Z A + (h (one l C + p) - h (one l A + p))/l

def Charged : Prop :=
  ∀ x v b p l (A : T), 0 < l → ∀ Z, 0 ≤ Z →
    ∃ f : T → M, Monotone f ∧ ∀ C, A ≤ C → f C ≤ s.embed C ∧
      Shades Y E (s.bill a x v b p l A C) Z (f C)

structure Basic : Prop where
  lip U : RadLip (s.ρ · U)
  cont U : ContinuousOn (s.ρ · U) (Ici 0)
  val U V Z : s.ρ Z (U ⊓ V) + s.ρ Z (U ⊔ V) = s.ρ Z U + s.ρ Z V
  contV (p) : ContinuousOn (fun z : Point ι => s.v z.1 z.2.1 z.2.2 p) (tube (Ici 0))
  ok {Z} : 0 ≤ Z → ∀ x, PressureOK (s.ρ Z) (s.v Z x)
  bdd : ∃ C, ∀ Z, 0 ≤ Z → s.ρ Z ⊤ ≤ C
  reg U : E.reg (s.embed U)
  inf U V : s.embed (U ⊓ V) = s.embed U ⊓ s.embed V
  sup U V : s.embed (U ⊔ V) = s.embed U ⊔ s.embed V
  read U : s.ρ 0 U = len (s.embed U)
  ordinary : s.Ordinary Y E
  charged : s.Charged a Y E

variable (W₀ : QCol ι → ℝ → Penalty M → ℝ)

def rent (m : QHerm ι → ℝ) (Z : QHerm ι) (x : QCol ι) : ℝ :=
  fderiv ℝ m Z (rankOne x)

structure Ends (K S : T) : Prop where
  le : K ≤ S
  embedK : s.embed K = i ⊥
  embedS : s.embed S = i ⊤
  dK : effective (s.ρ · K) Y = E.d (s.embed K)
  dS : effective (s.ρ · S) Y = E.d (s.embed S)
  rank : ∀ᶠ Z in 𝓝[≥] 0, m Z = s.ρ Z S - s.ρ Z K
  cap : ∀ᶠ Z in 𝓝[≥] 0, ∀ x,
    CapEnds (s.ρ Z) (s.v Z x) K S (rent m Z x) (a * ‖x‖^2)

def Reads : Prop :=
  ∀ x t p, W₀ x t (p.push s.embed) = s.v 0 x t p

structure House : Prop where
  good : GoodRank m
  usc : E.RegularUSC
  nonneg : 0 ≤ Y
  crop : E.Crops i (D.scalar Y nonneg) (-⟪G,Y⟫)
  pressure x t p : (∀ u ∈ p, D.reg u) →
    W x t p = pairLimit (W₀ x) (i ⊥) (i ⊤) (t - G.eval x) (p.push i)

variable {a G m D W i Y E s W₀}

theorem Shades.congr {r r' : QHerm ι → ℝ} {Z : QHerm ι} {u : M}
    (h : Shades Y E r Z u) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (eq : ∀ Z, 0 ≤ Z → r Z = r' Z) : Shades Y E r' Z u where
  reg := h.reg
  read := (eq Z hZ).symm.trans h.read
  rate := h.rate.congr <| eventually_mem_nhdsWithin.mono fun t ht => by
    change 0 < t at ht
    dsimp only
    rw [eq Z hZ, eq _ (add_nonneg hZ (smul_nonneg (le_of_lt ht) hY))]

theorem Basic.upper (h : s.Basic a Y E) (usc : E.RegularUSC) (U) :
    effective (s.ρ · U) Y ≤ E.d (s.embed U) := by
  apply effective_upper usc _ (h.reg U) (h.lip U) (h.read U)
  filter_upwards [pd_nhds_le self_mem_nhdsWithin] with Z hZ
  obtain ⟨f,_,hf⟩ := h.ordinary Z hZ
  obtain ⟨le,h⟩ := hf U
  exact ⟨_,h.reg,le,h.read,h.rate⟩

variable (s a m)

def region (K S : T) : Set (QHerm ι) :=
  {Z | 0 ≤ Z ∧ ContinuousAt (fderiv ℝ m) Z ∧
    m Z = s.ρ Z S - s.ρ Z K ∧ ∀ x,
    CapEnds (s.ρ Z) (s.v Z x) K S (rent m Z x) (a * ‖x‖^2)}

def make (K S : T) (w : Pad L → T) (α : Pad L → L) : Surface ι L where
  region := s.region a m K S
  α := α
  ρ C Z := s.ρ Z (w C)
  V p z := pairLimit (s.v z.1 z.2.1) K S z.2.2 (p.push w)
  VR R p z :=
    s.v z.1 z.2.1 (z.2.2 + R) (pairPen (p.push w) K S R) -
      (z.2.2 + R) * s.ρ z.1 K + rent m z.1 z.2.1

variable {s a m} {K S : T} {w : Pad L → T} {α : Pad L → L}

omit [RankLat L] [RankLat M] [Lattice T] [BoundedOrder T] in
private theorem change_eq (d : Ticket ι L) (R) (C) (z) :
    d.change ((s.make a m K S w α).VR R) C z =
      let h B := s.v z.1 z.2.1 (z.2.2 + R)
        (one d.ℓ (w B) + pairPen (d.p.push w) K S R)
      h C - h d.A := by
  simp [Ticket.change, make, Ticket.atLabel, pairPen, add_assoc]

theorem Basic.hasShadow (h : s.Basic a Y E)
    (hw : Monotone w) (hα : ∀ C, i (α C) = s.embed (w C))
    (d : Ticket ι L) (hab : d.A ≤ d.B) (hl : 0 < d.ℓ) (R)
    (p : Point ι) (hp : 0 ≤ p.1) (v) :
    (s.make a m K S w α).HasShadow a i Y E d R p v := by
  let z := s.make a m K S w α
  let x := p.2.1 - p.1.m * v
  let b := p.2.2 + R + a * p.1.eval v
  let P := pairPen (d.p.push w) K S R
  obtain ⟨f,hf,H⟩ := h.charged x v b P d.ℓ (w d.A) hl _ hp
  let F (C) := s.bill a x v b P d.ℓ (w d.A) (w C)
  change z.HasShadow ..
  unfold Surface.HasShadow
  intro Δ
  have eq C (t : ℝ) :
      let q := p + t • ray a Y v
      Δ C q + d.ℓ * z.ρ d.A q.1 = d.ℓ * F C (p.1 + t • Y) := by
    intro q
    have e : x + (p.1 + t • Y).m * v = q.2.1 := by
      change _ = p.2.1 + t • (Y.m * v)
      simp [x, Matrix.add_mul, ← add_assoc]
    have e' : b - a * (p.1 + t • Y).eval v = q.2.2 + R := by
      rw [eval_add, eval_smul]
      simp only [q, b, ray, DualVariation.drift, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
    unfold Δ F
    rw [change_eq, bill, e, e']
    dsimp only
    rw [mul_add, mul_div_cancel₀ _ hl.ne', add_comm]
    rfl
  have here C : Δ C p + d.ℓ * z.ρ d.A p.1 = d.ℓ * F C p.1 := by
    simpa using eq C 0
  have rank C (hc : d.A ≤ C) :
      Δ C p = d.ℓ * (len (f (w C)) - z.ρ d.A p.1) := by
    rw [← (H _ (hw hc)).2.read, mul_sub]
    exact eq_sub_of_add_eq (here C)
  refine ⟨_, (H _ (hw hab)).2.reg, rank _ hab, ?_, ?_⟩
  · intro C hc
    refine (rank C hc.1).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (len_mono (le_inf (hf (hw hc.2)) ?_)) _) hl.le)
    exact (H _ (hw hc.1)).1.trans_eq (hα C).symm
  · apply ((H _ (hw hab)).2.rate.const_mul hl.le).congr
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [here, eq d.B t, ← mul_sub, mul_div_assoc]

omit [BoundedOrder T] in
theorem origin (be : s.Ends a m i Y E K S)
    (hr : s.Reads W₀)
    (g : House G m D W i Y E W₀)
    (hα : ∀ C, i (α C) = s.embed (w C)) (rg : ∀ C, D.reg (α C))
    (p x t) :
    (s.make a m K S w α).V p (0,x,t-G.eval x) = W x t (p.push α) := by
  have reg : ∀ u ∈ p.push α, D.reg u := by
    intro u hu
    obtain ⟨_,_,rfl⟩ := (mem_push ..).mp hu
    exact rg _
  have eq : (p.push w).push s.embed = (p.push α).push i := by
    rw [push_push, push_push]
    exact p.push_congr (fun _ _ => (hα _).symm)
  rw [g.pressure _ _ _ reg]
  dsimp only [make, pairLimit]
  congr 1
  funext R
  rw [pairApprox, pairApprox, ← hr, ← hr,
    push_pairPen, push_pairPen, eq, be.embedK, be.embedS]

theorem Basic.mono (h : s.Basic a Y E) : Monotone s.embed := by
  intro U V hUV
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr hUV]

omit [BoundedOrder T] in
theorem Ends.near (be : s.Ends a m i Y E K S) (hm : GoodRank m) :
    s.region a m K S ∈ 𝓝[≥] 0 :=
  eventually_mem_nhdsWithin.and ((hm.eventually_cont_fderiv.filter_mono
    nhdsWithin_le_nhds).and (be.rank.and be.cap))

omit [Lattice T] [BoundedOrder T] [RankLat M] in
theorem cont_rent :
    ContinuousOn (fun z : Point ι => rent m z.1 z.2.1) (tube (s.region a m K S)) := by
  unfold rent
  refine ContinuousOn.clm_apply (fun z hz => ?_) (by fun_prop)
  exact (hz.2.1.comp continuous_fst.continuousAt).continuousWithinAt

private theorem Basic.cont_aux (h : s.Basic a Y E) (R : ℝ) :
    (∀ p, ContinuousOn (fun z : Point ι => s.v z.1 z.2.1 (z.2.2+R) p)
      (tube (s.region a m K S))) ∧
      ContinuousOn (fun z => s.ρ z.1 K) (tube (s.region a m K S)) := by
  let f (z : Point ι) : Point ι := (z.1, z.2.1, z.2.2+R)
  exact ⟨fun p => (h.contV p).comp (show ContinuousOn f _ by unfold f; fun_prop)
      (fun _ hz => hz.1),
    (h.cont K).comp continuousOn_fst (fun _ hz => hz.1)⟩

omit [RankLat L] in
theorem Basic.contR (h : s.Basic a Y E) (R p) :
    ContinuousOn ((s.make a m K S w α).VR R p) (tube (s.region a m K S)) := by
  obtain ⟨hv,hk⟩ := h.cont_aux (m := m) (K := K) (S := S) R
  exact ((hv _).sub ((continuousOn_snd.snd.add continuousOn_const).mul hk)).add cont_rent

omit [RankLat L] in
theorem Basic.eqv (h : s.Basic a Y E) (p p' : Penalty (Pad L))
    (he : ∀ f, p.sum f = p'.sum f) :
    EqOn ((s.make a m K S w α).V p) ((s.make a m K S w α).V p')
      (tube (s.region a m K S)) := by
  intro z hz
  have eq (t A R) :
      s.v z.1 z.2.1 t (pairPen (p.push w) K A R) =
      s.v z.1 z.2.1 t (pairPen (p'.push w) K A R) :=
    (h.ok hz.1 _).congr_sum _ (fun _ => by
      simp only [pairPen, add_sum, push_sum, he])
  dsimp only [make, pairLimit]
  congr 1
  funext R
  rw [pairApprox, pairApprox, eq, eq]

theorem width_approx (r : T → ℝ) (P : ℝ → Penalty T → ℝ)
    (ok : PressureOK r P) (p : Penalty T) (t u R) :
    pairApprox P K S t p R - pairApprox P K S u p R ≤ r ⊤ * |t-u| := by
  unfold pairApprox
  rcases le_total t u with h|h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have le := add_le_add_left h R
    cash only [ok.mono (pairPen p K S R) le, ok.width_le (pairPen p K K R) le]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have le := add_le_add_left h R
    cash only [ok.width_le (pairPen p K S R) le, ok.mono (pairPen p K K R) le]

namespace Basic

variable (h : s.Basic a Y E) (hle : K ≤ S) (hw : Monotone w)
    (wk : w ⊥ = K) (ws : w ⊤ = S)
include h hle hw wk ws

private theorem joint (p) (z) (hz : z ∈ tube (s.region a m K S)) :
    let u := s.make a m K S w α
    ContinuousWithinAt (u.V p) (tube u.region) z ∧
      Tendsto (fun q => u.VR q.1 p q.2) (atTop ×ˢ 𝓝[tube u.region] z) (𝓝 (u.V p z)) := by
  intro u
  have lo : ∀ y ∈ p.push w, K ≤ y := by
    intro y hy
    obtain ⟨_,_,rfl⟩ := (mem_push ..).mp hy
    exact wk ▸ hw bot_le
  have hi : ∀ y ∈ p.push w, y ≤ S := by
    intro y hy
    obtain ⟨_,_,rfl⟩ := (mem_push ..).mp hy
    exact ws ▸ hw le_top
  have claim {J : Type} {f : J → Point ι} {l : Filter J} (hf : Tendsto f l (𝓝[tube u.region] z)) :
      Tendsto (fun j => u.V p (f j)) l (𝓝 (u.V p z)) ∧
      ∀ R : J → ℝ, Tendsto R l atTop → Tendsto (fun j => u.VR (R j) p (f j)) l (𝓝 (u.V p z)) := by
    have laws (y) (hy : y ∈ tube (s.region a m K S)) :
        PressureOK (s.ρ y.1) (s.v y.1 y.2.1) ∧
          ∃ slope, CapEnds (s.ρ y.1) (s.v y.1 y.2.1) K S (rent m y.1 y.2.1) slope :=
      ⟨h.ok hy.1 _, _, hy.2.2.2 _⟩
    have hf' := hf.mono_right nhdsWithin_le_nhds
    have H := (hz.2.2.2 z.2.1).tendsto_joint (h.ok hz.1 _) hle lo hi
      (r' := fun j => s.ρ (f j).1)
      (W' := fun j => s.v (f j).1 (f j).2.1)
      (c' := fun j => rent m (f j).1 (f j).2.1)
      ((hf.eventually eventually_mem_nhdsWithin).mono fun _ => laws _)
      (((h.cont_aux 0).2 z hz).tendsto.comp hf)
      ((cont_rent z hz).tendsto.comp hf)
      (continuous_snd.snd.continuousAt.tendsto.comp hf') (fun R q => ((h.cont_aux R).1 q z hz).tendsto.comp hf)
    exact ⟨H.1, fun R hR => (H.2 R hR).1⟩
  exact ⟨(claim tendsto_id).1, (claim tendsto_snd).2 _ tendsto_fst⟩

omit ws in
private theorem width (p) :
    LipWidth ((s.make a m K S w α).V p) (s.region a m K S) := by
  obtain ⟨C,hC⟩ := h.bdd
  refine ⟨C, fun Z hz x t u => ?_⟩
  have lo : ∀ y ∈ p.push w, K ≤ y := by
    intro y hy
    obtain ⟨_,_,rfl⟩ := (mem_push ..).mp hy
    exact wk ▸ hw bot_le
  have conv := (hz.2.2.2 x).tendsto_pairApprox (h.ok hz.1 _) hle lo
  exact le_of_tendsto ((conv t).sub (conv u)) (Eventually.of_forall fun R =>
    (width_approx _ _ (h.ok hz.1 _) _ t u R).trans
      (mul_le_mul_of_nonneg_right (hC Z hz.1) (abs_nonneg _)))

omit hw [RankLat L] in
private theorem endV (b : ℝ) (hb : 0 < b) (z) (hz : z ∈ tube (s.region a m K S))
    (lo : 0 < z.2.2) (hi : z.2.2 < 2*b-a*‖z.2.1‖^2) :
    let V := (s.make a m K S w α).V
    V (one (2*b) ⊤) z - V (one (2*b) ⊥) z = terminal m z := by
  have ok := h.ok hz.1 z.2.1
  have cap := hz.2.2.2 z.2.1
  dsimp only [make]
  rw [one_push, one_push, ws, wk, cap.pairLimit_upper ok hle (by simp) lo.le,
    cap.pairLimit_lower ok hle (by simp) (by
      rw [mass_one, max_eq_left (by positivity)]
      exact lt_sub_iff_add_lt.mp hi |>.le), sub_zero, ← hz.2.2.1]
  rfl

omit hle hw wk ws in
theorem good (be : s.Ends a m i Y E K S)
    (hr : s.Reads W₀) (g : House G m D W i Y E W₀) :
    (s.canvas Y K S).Good a G m D W i Y E where
  reg := h.reg
  inf := h.inf
  sup := h.sup
  upper := h.upper g.usc
  pair _ _ := effective_pair (h.lip _) (h.lip _) (h.lip _) (h.lip _)
    (Eventually.of_forall (h.val _ _)) Y
  le := be.le
  fK := be.embedK
  fS := be.embedS
  dK := be.dK.trans (congrArg _ be.embedK)
  dS := be.dS.trans (congrArg _ be.embedS)
  realize w hw wk ws := by
    change w ⊥ = K at wk
    change w ⊤ = S at ws
    have lift (C) : ∃ x, i x = s.embed (w C) :=
      g.crop.surj (by rw [← be.embedK, ← wk]; exact h.mono (hw bot_le))
        (by rw [← be.embedS, ← ws]; exact h.mono (hw le_top))
    choose α hα using lift
    have rg (C) : D.reg (α C) := g.crop.reg_iff.mp (by rw [hα]; exact h.reg _)
    refine ⟨s.make a m K S w α, ?_, hα, fun _ => rfl⟩
    exact {
      near := be.near g.good
      reg := rg
      read C := (h.read _).trans (congrArg len (hα C).symm)
      lip C := h.lip _
      cont C := (h.cont _).mono (fun _ hz => hz.1)
      contV p z hz := (h.joint be.le hw wk ws p z hz).1
      widthV := h.width be.le hw wk
      eqv := h.eqv
      originV := origin be hr g hα rg
      endV := h.endV be.le wk ws
      contR R p _ := h.contR R p
      tendstoR p z hz := (h.joint be.le hw wk ws p z hz).2
      shadow d hab hl R _ p hp _ := h.hasShadow hw hα d hab hl R p hp.1
    }

end Basic
end Station
end OAI.NumberTheory.BSD.C10.Var

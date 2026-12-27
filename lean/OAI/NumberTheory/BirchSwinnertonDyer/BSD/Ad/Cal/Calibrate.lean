module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.AirTail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Fit

/-!
# Calibration on a tile

Normalize a spelling to actual basis changes. If geometry is sufficiently
accurate at this tile, the arithmetic gate sends the external marker to
a point satisfying three squared-distance inequalities. These are exactly
what we'll use in CAT rectangle comparison.

Here the external marker is abstract; later we'll build it and prove the
swap inequality. Likewise, the field just has to satisfy the certification
criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  (b : Batch L t a) (T : Tile) (ω : Draw spine) (j : ℕ)

abbrev Address := Equiv.Perm (T.mail b.I)
abbrev DeskGate := Gate (T.world ω).e (T.board b.I j) (T.board b.I j)
abbrev Drum := Mat (T.board b.I j) (T.board b.I j) Poly

variable {b T} in
variable {j} in
def drum (G : Drum b T j) : DeskGate b T ω j := ω.gate G

def dst (p : ℤ) (g : L.G) : Address b T := (move b T p g).toEquiv

variable {b T ω}

def plug (ω : Draw spine) (e : Address b T) : DeskGate b T ω j :=
  .perm (T.pin j (solo e))

variable {j}

def addr (e : Address b T) : EndChange b T j :=
  T.sticker j (solo e)

def duo (A W : EndChange b T j) (s f : Address b T) : EndChange b T j :=
  (addr f).symm.mul (W.mul (A.mul (addr s)))

/-! ## Normalization -/

variable {σ C acc : ℝ} {u : Position b} {g : L.G} {p : ℤ}

lemma LoopGate.normalize {A : EndOp b T j} (h : LoopGate b T j σ C A) :
    ∃ B : EndChange b T j,
      LoopGate b T j σ C B.mat ∧ (∀ᶠ i in spine.u, B.mat i = A i) ∧
      spine.Cost B.mat 0 ∧ spine.Cost B.inv 0 := by
  obtain ⟨s,hs,v,hv,ha⟩ := h.approx
  let E := T.sticker j (shear s)
  have h₁ : spine.Cost E.mat 0 := .perm _
  have h₂ : spine.Cost E.inv 0 := .perm (T.pin j (shear s)).symm
  have h₃ : spine.Cost (E.mat - A) v := by simpa using ha.neg
  obtain ⟨B,hB,h₁,h₂⟩ := h₁.perturb h₂ h₃ (by rwa [add_zero])
  obtain ⟨n,hn,h⟩ := h.cert
  refine ⟨B,⟨⟨n,hn,h.congr hB⟩,s,hs,v,hv,ha.congr_eval ?_⟩,hB,h₁,h₂⟩
  exact hB.mono fun i hi => by simp [hi]

lemma Spells.normalize {G : EndOp b T j} (h : Spells b T j σ C acc u p g G) :
    ∃ (A W : EndChange b T j) (s : Address b T),
      LoopGate b T j σ C A.mat ∧ ArcGate b T j σ C u W ∧
      spine.Cost A.mat 0 ∧ spine.Cost A.inv 0 ∧
      spine.Cost (G - (duo A W s (dst b T p g)).mat) (-acc) := by
  obtain ⟨A,W,s,hA,hW,hG⟩ := h
  obtain ⟨B,hB,e,h₁,h₂⟩ := hA.normalize
  refine ⟨B,W,s,hB,hW,h₁,h₂,hG.congr_eval ?_⟩
  exact e.mono fun i hi => by simp [duo,addr,dst,hi,-Tile.sticker_symm]

variable {G : Drum b T j}

lemma addr_cost (j : ℕ) (s : Address b T) :
    spine.Cost (addr (j:=j) s).mat 0 := .perm _

lemma addr_inv_cost (j : ℕ) (s : Address b T) :
    spine.Cost (addr (j:=j) s).inv 0 :=
  .perm (T.pin j (solo s)).symm

lemma Spells.works {q} {z} (h : Spells b T j σ C acc u p g (eval G q z))
    (hacc : C * (T.k * T.d j) < acc) :
    Works spine G q z (C * (T.k * T.d j)) := by
  obtain ⟨A,W,s,_,hW,h₁,h₂,hG⟩ := h.normalize
  let f := dst b T p g
  refine Works.of_close (u:=duo A W s f) (t:= -acc) ?_ ?_ ?_ (by linarith only [hacc])
  · have k := (addr_inv_cost j f).mm (hW.cost.mm (h₁.mm (addr_cost j s)))
    simp only [add_zero,zero_add] at k
    exact k
  · have k := (((addr_inv_cost j s).mm h₂).mm hW.costInv).mm (addr_cost j f)
    simp only [add_zero,zero_add] at k
    exact k
  · simpa using hG.neg

/-- Compatibility at the actual draw. -/
abbrev Song (σ C acc : ℝ) (u : Position b) (p : ℤ) (g : L.G)
    (ω : Draw spine) (G : Drum b T j) :=
  Spells b T j σ C acc u p g (eval G ω.g ω.z)

def duet (A W : DeskGate b T ω j) (s f : Address b T) : DeskGate b T ω j :=
  (((plug j ω s).trans A).trans W).trans (plug j ω f).symm

lemma plug_modest (j : ℕ) (ω : Draw spine) (s : Address b T) :
    (plug j ω s).Modest 0 := .perm _

lemma duet_modest {A W : DeskGate b T ω j} {r : ℝ}
    (ha : A.Modest 0) (hw : W.Modest r) (s f : Address b T) :
    (duet A W s f).Modest r := by
  have h := (((plug_modest j ω s).trans ha).trans hw).trans (plug_modest j ω f).symm
  simp only [add_zero,zero_add] at h
  exact h

lemma Song.modest (h : Song σ C acc u p g ω G) (hacc : C * (T.k * T.d j) < acc) :
    (drum ω G).Modest (C * (T.k * T.d j)) :=
  let m := ω.gate_cost (Spells.works h hacc)
  ⟨m.1,m.2⟩

lemma Song.as_duet (h : Song σ C acc u p g ω G) (hacc : C * (T.k * T.d j) < acc) :
    ∃ (A W : DeskGate b T ω j) (s : Address b T),
      LoopGate b T j σ C A.mat ∧ ArcGate b T j σ C u W.change ∧
      A.Modest 0 ∧ W.Modest (C * (T.k * T.d j)) ∧
      (T.world ω).e.Cost ((drum ω G).mat - (duet A W s (dst b T p g)).mat) (-acc) := by
  obtain ⟨A,W,s,hA,hW,h₁,h₂,hG⟩ := Spells.normalize h
  refine ⟨⟨A,.tame h₁.tame h₂.tame⟩, ⟨W,.tame hW.cost.tame hW.costInv.tame⟩,s,
    hA,hW,⟨h₁,h₂⟩,⟨hW.cost,hW.costInv⟩,hG.congr_eval ?_⟩
  filter_upwards [ω.gate_agrees (Spells.works h hacc)] with i hi
  simp only [Mat.sub_apply,←hi]
  rfl

/-! ## The shot and its target -/

def seat (j : ℕ) (x y : Note b T ω) : Desk b T ω j :=
  mount j (x ⊗ₛ y)

@[simp] lemma seat_zero (j : ℕ) : seat j (0 : Note b T ω) 0 = 0 := by simp [seat]

lemma seat_dist (j : ℕ) (x y x' y' : Note b T ω) :
    dist (seat j x y) (seat j x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [seat,seat,dist_mount,Flight.dist_sq_ten]

@[simp] lemma seat_left (j : ℕ) (x y y' : Note b T ω) :
    dist (seat j x y) (seat j x y') = dist y y' := by simp [seat]

@[simp] lemma seat_right (j : ℕ) (x x' y : Note b T ω) :
    dist (seat j x y) (seat j x' y) = dist x x' := by simp [seat]

lemma plug_seat (j : ℕ) (s : Address b T) (x y : Note b T ω) :
    (seat j x y).act (plug j ω s) = seat j (s ◂ₛ x) y := by
  refine (pin_mount j (solo s) _).trans ?_
  rw [solo_ten]
  rfl

/-- The point measured (after destination permutation). -/
def shot (G : Drum b T j) (f : Address b T) (y : Note b T ω) : Desk b T ω j :=
  ((seat j 0 y).act (drum ω G)).act (plug j ω f)

lemma shot_dist (G : Drum b T j) (f : Address b T) (y x y' : Note b T ω) :
    dist (shot G f y) (seat j (f ◂ₛ x) y') =
      dist ((seat j 0 y).act (drum ω G)) (seat j x y') := by
  rw [shot,←plug_seat,Air.dist_act]

/-- Three squared-distance defects of an arithmetic shot against main
target `x`, with external marker `y`, at most `ε` times the unit r. -/
structure Hit (ε : ℝ) (o : Desk b T ω j) (x y : Note b T ω) : Prop where
  origin : dist o 0 ^ 2 ≤ dist y 0 ^ 2 + ε * T.r
  swap : 2 * dist y 0 ^ 2 ≤ dist o (seat j 0 y) ^ 2 + ε * T.r
  target : dist o (seat j x y) ^ 2 ≤ dist y 0 ^ 2 + ε * T.r

variable {y x : Note b T ω} {v : Position b → Note b T ω}
    {ε K δ : ℝ}

/-- Conditions from the grid geometry at slack δ. -/
structure Ready (K : ℝ) (j : ℕ) (σ C δ : ℝ)
    (v : Position b → Note b T ω) (u : Position b)
    (x y : Note b T ω) : Prop where
  eta_le : eta j ≤ δ
  size : dist y 0 ^ 2 ≤ K * T.r
  aux_size : dist (v (aux b)) 0 ^ 2 ≤ dist y 0 ^ 2 + δ * T.r
  short : dist (v u) x ≤ δ * T.w
  fit : Fit j σ C true δ (fun z => v z ⊗ₛ y)
  mark : (seat j 0 y).Controlled 0 (K*T.r)
  start : (seat j (v (aux b)) y).Controlled 0 (K*T.r)
  stop : (seat j (v u) y).Controlled 0 (K*T.r)
  swap (A : DeskGate b T ω j) :
    LoopGate b T j σ C A.mat → A.Modest 0 →
      2 * dist y 0 ^ 2 ≤ dist ((seat j 0 y).act A) (seat j 0 y) ^ 2

/-! ### Quantitative choices -/

/-- A sufficient setting of the slack δ and required accuracy
factor `P`. Uniform in tile, etc. -/
def Setting (C K ε δ P : ℝ) : Prop :=
  1 ≤ C ∧ 0 ≤ K ∧ C < P ∧
    ∃ ζ Δ M, 0 < M ∧ M ≤ P ∧ Air.Brake K ζ Δ M ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      overhead C * δ ≤ min Δ ζ ∧ δ ≤ ζ ∧ (2*K+35)*ζ ≤ ε

lemma Setting.exists (hc : 1 ≤ C) (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ δ > 0, ∃ P > 0, Setting C K ε δ P := by
  let ζ := min 1 (ε / (2*K+35))
  have hz : 0 < ζ := by unfold ζ; positivity
  have hc' : 0 < C := one_pos.trans_le hc
  have ho := overhead_pos hc'
  obtain ⟨Δ,hΔ,M,hM,h⟩ := Air.brake K hz
  exact ⟨min ζ (min Δ ζ / overhead C),by positivity,M+C,by positivity,hc,hk,
    by linarith only [hM],ζ,Δ,M,hM,by linarith only [hc'],h,hz,min_le_left ..,
    (le_div_iff₀' ho).mp (min_le_right ..),min_le_left ..,
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)⟩

private lemma relax {a b w ζ : ℝ} (hz : 0 < ζ) (hone : ζ ≤ 1) (ha : 0 ≤ a)
    (h : a ≤ b + 4*ζ*w) :
    a^2 ≤ b^2 + ζ*b^2 + 32*ζ*w^2 := by
  refine (pow_le_pow_left₀ ha h 2).trans ?_
  linarith only [mul_nonneg hz.le (sq_nonneg (b-4*w)),
    mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hone)) (sq_nonneg w)]

private lemma relax_up {a b s ζ : ℝ} (hk : 0 ≤ K)
    (hz : 0 < ζ) (hone : ζ ≤ 1) (he : (2*K+35)*ζ ≤ ε)
    (hs : s ≤ K * T.r) (hb : b^2 ≤ s + ζ*T.r) (ha : 0 ≤ a)
    (h : a ≤ b + 4*ζ*T.w) :
    a^2 ≤ s + ε*T.r := by
  have hk' : b^2 ≤ (K+1)*T.r := by
    linarith only [hs,hb,mul_le_mul_of_nonneg_right hone T.r_pos.le]
  have h' := relax hz hone ha h
  rw [T.w_sq] at h'
  linarith only [h',hb,mul_le_mul_of_nonneg_left hk' hz.le,
    mul_le_mul_of_nonneg_right he T.r_pos.le, mul_pos hz T.r_pos,
    mul_nonneg hk (mul_pos hz T.r_pos).le]

private lemma relax_down {a b s ζ : ℝ} (hk : 0 ≤ K)
    (hz : 0 < ζ) (hone : ζ ≤ 1) (he : (2*K+35)*ζ ≤ ε)
    (hs : s ≤ K * T.r) (ha : 2*s ≤ a^2) (han : 0 ≤ a)
    (h : a ≤ b + 4*ζ*T.w) :
    2*s ≤ b^2 + ε*T.r := by
  have he' : 0 ≤ ε := (by positivity : 0 ≤ (2*K+35)*ζ).trans he
  rcases le_total (2*s) (b^2) with k|k
  · exact k.trans (le_add_of_nonneg_right (mul_nonneg he' T.r_pos.le))
  have h' := relax hz hone han h
  rw [T.w_sq] at h'
  have hk' : b^2 ≤ 2*K*T.r := by linarith only [k,hs]
  linarith only [h',ha,mul_le_mul_of_nonneg_left hk' hz.le,
    mul_le_mul_of_nonneg_right he T.r_pos.le, mul_pos hz T.r_pos]

/-! ### Calibration -/

private lemma close_hit (r : Ready K j σ C δ v u x y) {ζ : ℝ}
    (hk : 0 ≤ K) (hz : 0 < ζ) (hone : ζ ≤ 1) (he : (2*K+35)*ζ ≤ ε) (hd : δ ≤ ζ)
    (A W : DeskGate b T ω j)
    (ha : LoopGate b T j σ C A.mat) (h₀ : A.Modest 0)
    (hw : W.Modest (ζ*T.w / (T.world ω).μ))
    (o : Desk b T ω j) :
    let E := seat j 0 y
    let P := seat j (v (aux b)) y
    dist (P.act A) P ≤ ζ*T.w →
    dist (E.act W) E ≤ ζ*T.w →
    dist (P.act W) (seat j (v u) y) ≤ ζ*T.w →
    dist o ((E.act A).act W) ≤ ζ*T.w →
    Hit ε o x y := by
  intro E P h₁ h₂ h₃ h₄
  let q := ζ*T.w
  have hq := (mul_pos hz T.w_pos).le
  constructor
  · apply relax_up hk hz hone he r.size (le_add_of_nonneg_right (mul_pos hz T.r_pos).le)
      dist_nonneg
    calc
      dist o _ ≤ q + dist ((E.act A).act W) 0 := (dist_triangle ..).trans (add_le_add h₄ le_rfl)
      _ ≤ q + (dist E 0 + q) := by
        rw [← Air.act_trans]
        have m := (h₀.trans hw).dist_air
        rw [zero_add,mul_div_cancel₀ _ (T.world ω).μ_pos.ne'] at m
        exact add_le_add le_rfl ((dist_triangle ..).trans
          (add_le_add (Air.dist_act ..).le m))
      _ ≤ _ := by
        have : dist E 0 = dist y 0 := by simpa [E] using seat_left j 0 y 0
        dsimp only [q]
        linarith only [this,hq]
  · apply relax_down hk hz hone he r.size (r.swap A ha h₀) dist_nonneg
    rw [← Air.dist_act W,dist_comm]
    exact (dist_triangle4 _ E o _).trans (by
      rw [dist_comm E o]
      linarith only [h₂,h₄,hq])
  · apply relax_up hk hz hone he r.size (r.aux_size.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd T.r_pos.le))) dist_nonneg
    have h : dist (E.act A) P ≤ dist (v (aux b)) 0 + q := by
      refine (dist_triangle _ (P.act A) _).trans (add_le_add ?_ h₁)
      rw [Air.dist_act,dist_comm E]
      exact (seat_right ..).le
    refine (dist_triangle4 o (P.act W) (seat j (v u) y) _).trans ?_
    have d := dist_triangle o ((E.act A).act W) (P.act W)
    rw [Air.dist_act] at d
    rw [seat_right]
    unfold q at h
    linarith only [d,h,h₃,h₄,r.short,mul_le_mul_of_nonneg_right hd T.w_pos.le]

variable {ζ Δ M : ℝ}

private lemma drive (H : Air.Brake K ζ Δ M) (hc : 1 ≤ C)
    (hη : eta j ≤ δ) (hd : overhead C * δ ≤ Δ)
    {F : DeskGate b T ω j} (hf : F.Modest (C * (T.k * T.d j)))
    {u' : Position b} {sh : Bool}
    (cert : ∃ n : ℕ, n ≤ C ∧ Cert b T j σ C sh u u' F.mat n)
    (fit : Fit j σ C sh δ (fun z => v z ⊗ₛ y))
    (hx : (seat j (v u) y).Controlled 0 (K*T.r))
    (hy : (seat j (v u') y).Controlled 0 (K*T.r)) :
    dist ((seat j (v u) y).act F) (seat j (v u') y) ≤ ζ*T.w := by
  have hc' := (one_pos.trans_le hc).le
  have hd' := mul_le_mul_of_nonneg_right hd T.w_pos.le
  obtain ⟨n,hn,h⟩ := cert
  rw [← T.w_sq] at hx hy
  exact H.transports T.w_pos
    ((modest_flat hf hc' hη).mono
      (div_le_div_of_nonneg_right hd' (T.world ω).μ_pos.le))
    ((h.leak_flat (by linarith only [hn,hc']) hc' hη fit).trans hd') hx hy

/-- Calibration: squared-distance defects at the chosen tolerance. -/
theorem Song.hit (h : Song σ C acc u p g ω G)
    {P : ℝ} (hs : Setting C K ε δ P) (hp : P*T.R ≤ acc)
    (r : Ready K j σ C δ v u x y) :
    Hit ε (shot G (dst b T p g) y) x y := by
  obtain ⟨hc,hk,hP,ζ,Δ,M,hM,hm,H,hz,hone,hδ,hd,he⟩ := hs
  have hc' := (one_pos.trans_le hc).le
  have hacc : C * (T.k * T.d j) < acc :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (T.k_d_le j) hc')
      ((mul_lt_mul_of_pos_right hP T.R_pos).trans_le hp)
  obtain ⟨A,W,s,ha,hw,h₀,h₁,h₂⟩ := h.as_duet hacc
  have hΔ := hδ.trans (min_le_left ..)
  apply close_hit r hk hz hone he hd A W ha h₀
  · exact (modest_flat h₁ hc' r.eta_le).mono
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hδ.trans (min_le_right ..)) T.w_pos.le)
        (T.world ω).μ_pos.le)
  · exact drive H hc r.eta_le hΔ
      (h₀.mono (mul_nonneg hc' (mul_nonneg T.k_pos'.le (T.d_pos j).le)))
      ha.cert r.fit r.start r.start
  · exact drive (v:=fun _ => 0) H hc r.eta_le hΔ h₁ hw.cert
      (.extra ((eta_pos j).le.trans r.eta_le) y) r.mark r.mark
  · exact drive H hc r.eta_le hΔ h₁ hw.cert r.fit.no_shears r.start r.stop
  · have k := modest_flat (duet_modest h₀ h₁ s (dst b T p g)) hc' r.eta_le
    have d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ T.w_pos.le)
      (T.world ω).μ_pos.le
    have e : M * T.w / (T.world ω).μ ≤ acc := calc
      _ ≤ M * T.R := (div_le_iff₀' (T.world ω).μ_pos).mpr (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (T.μR_one ω) hM.le)
      _ ≤ acc := (mul_le_mul_of_nonneg_right hm T.R_pos.le).trans hp
    have t := r.mark
    rw [← T.w_sq] at t
    have h' := H.perturbs T.w_pos (h₂.mono (neg_le_neg e)) (k.mono d) t
    rw [duet,← Air.dist_act (plug j ω (dst b T p g))] at h'
    simpa only [Air.act_trans,Air.act_act_symm,plug_seat,Flight.perm_zero,shot] using h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

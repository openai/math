module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Barrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.GlobalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Field

/-!
# Repeating the bad tile

If a height failure gives a binary decomposition on powers, use a
sufficiently large power as tile. A fixed list of tensor value tests
will guarantee the right split parameters on any other placement,
at any (small) scale.

We abstract the geometric objective (Boosts). It yields packages,
hence height.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open H Topology

variable {E P Q I K : Type} [Field K] [NumberField K] [Places K]
variable {F : TF E K}

def Controls (F : TF E K) (Z : Finset (Ten E K)) (m : ℝ) (G : TF E K) :=
  ∀ z ∈ Z, G.real z ≤ m * (F.real z + 1)

/-- Local split test for a bad tile. -/
def Cut (F : TF E K) (Z : Finset (Ten E K)) (t : Ten E K)
    (v : Place K) (a : ℝ) :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ {S : Type 1} (m : S → ℝ) (G : S → TF E K),
    (∀ i, 0 ≤ m i) → (∀ i, Controls F Z (m i) (G i)) →
      Split v G (fun i ↦ m i * r) t (fun i ↦ m i * (F.real t - 11 - r*a))

variable {Z Z' : Finset (Ten E K)} {t : Ten E K} {v : Place K}

lemma Cut.mono {a} (h : Cut F Z t v a) (l : Z ⊆ Z') : Cut F Z' t v a :=
  let ⟨_,p,c⟩ := h
  ⟨_,p,fun m G e g ↦ c m G e (fun i x hx ↦ g i x (l hx))⟩

omit [NumberField K] [Places K] in
lemma Controls.transfer {G : TF E K} {m b} (h : Controls F Z m G) (hm : 0 ≤ m)
    (tZ : t ∈ Z) (e : F t ≤ (b : ℝ)) :
    G t ≤ ↑(m*(b+1)) := by
  by_cases p : t.NZ
  · rw [← F.coe_real p, WithBot.coe_le_coe] at e
    rw [← G.coe_real p, WithBot.coe_le_coe]
    exact (h _ tZ).trans (by gcongr)
  rw [(G.eq_bot_iff _).mpr p]
  exact bot_le

def tax (F : TF E K) (s : Finset E) (r : ℝ) :=
  (13 + 2*(F.width s * Real.log 2) + r * Real.log 2)/r

lemma makeCut (tr : F.Triv) {s} (on : t.On s) {r b L : ℝ}
    (hr : 0 < r) (hL : 1 ≤ L)
    (ht : VBound v t.val (L-b-1))
    (h : ∃ x y, t.val = x + y ∧ F (t.tensor x) ≤ ↑(F.real t - r*L) ∧ VBound v y (-b)) :
    ∃ Z, Cut F Z t v (b - tax F s r) := by
  classical
  obtain ⟨x,y,e,hx,ly⟩ := h
  have L0 : 0 ≤ L := zero_le_one.trans hL
  have lx : VBound v x (L-b) := by
    rw [← add_sub_cancel_right x y, ← e, ← sub_add_cancel (L-b) 1]
    exact ht.sub (ly.mono (by linarith only [hL]))
  let W := F.width s * Real.log 2
  have py : F (t.tensor y) ≤ ↑(F.real t + W) := by
    rw [show y = t.val + (-1:K) • x by simp [e], WithBot.coe_add]
    exact (F.add_le on _ _).trans (add_le_add (max_le (price_le _ _)
      ((price_smul (x := t.tensor x) tr _).trans (hx.trans
        (WithBot.coe_le_coe.mpr (sub_le_self _ (by positivity)))))) le_rfl)
  have w0 : 0 ≤ W := mul_nonneg (F.width_nonneg s) log_two_pos.le
  refine ⟨{t.tensor x,t.tensor y,Ten.diag K s Bool},r,hr.le,?_⟩
  intro S m G hm c
  refine split_two (f := fun i ↦ m i*(F.real t + W + 1 - r*b)) on e
    ⟨lx,fun i ↦ ?_⟩ ⟨ly,fun i ↦ ?_⟩ (fun i ↦ ?_)
  · exact ((c i).transfer (hm i) (by simp) hx).trans (WithBot.coe_le_coe.mpr
      (by linarith only [mul_nonneg (hm i) w0]))
  · exact ((c i).transfer (hm i) (by simp) py).trans (WithBot.coe_le_coe.mpr
      (by apply le_of_eq; ring))
  · have g : (G i).width s * Real.log 2 ≤ m i*(W+1) := by
      simpa [TF.real_diag, Nat.card_eq_fintype_card] using c i (Ten.diag K s Bool) (by simp)
    rw [tax,mul_sub r, mul_div_cancel₀ _ hr.ne']
    change _ ≤ m i*(F.real t - 11 - (r*b - (13+2*W+r*Real.log 2)))
    linarith only [g]

lemma finite_active (s : Finset (FPlace K)) : Finite {v // active s v} := by
  refine Finite.of_surjective (Sum.elim
    (fun v : s ↦ ⟨.finite v,v.2⟩)
    (fun v : IPlace K ↦ ⟨.infinite v,trivial⟩)) ?_
  rintro ⟨(v | v),h⟩
  · exact ⟨Sum.inl ⟨v,h⟩,rfl⟩
  · exact ⟨Sum.inr v,rfl⟩

lemma height_of_tile (tr : F.Triv)
    (h : ∀ (t : Ten E K), t.NZ → t.Integral → ∀ Z (s : Finset (FPlace K)) (a : Place K → ℝ),
      (∀ v, active s v → Cut F Z t v (a v)) → gross s a ≤ 0) :
    F.GlobalCondition := by
  classical
  intro t tn ti s a b δ hδ split
  let u (v : Place K) := match v with
    | .finite v => a v
    | .infinite v => b v
  change gross s u ≤ 0
  by_contra! g
  obtain ⟨R,hR,tb⟩ := uniform_bound (basic_int.mp ti)
  let L v := R+|u v|+1
  have hL v : 1 ≤ L v := le_add_of_nonneg_left (by positivity)
  let r v := δ / L v
  let d v := tax F t.support (r v)
  obtain ⟨N,hN⟩ := exists_nat_gt (gross s d / gross s u)
  obtain ⟨n,en,p,q⟩ := split (N+1)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (show 0 < n by omega)
  let w := (n:ℝ) • u - d
  have c (v) (hv : active s v) : ∃ Z, Cut F Z (t^n) v (w v) := by
    have l : 0 < L v := zero_lt_one.trans_le (hL v)
    refine makeCut tr (Box.On.pow t.on_support n) (div_pos hδ l)
      (one_le_mul_of_one_le_of_one_le n1 (hL v)) ?_ ?_
    · refine ((tb v).pow n).mono ?_
      change (n:ℝ)*R ≤ n*(R+|u v|+1) - n*u v - 1
      linarith only [n1,mul_le_mul_of_nonneg_left (le_abs_self (u v))
        (Nat.cast_nonneg (α := ℝ) n)]
    · rw [TF.real_pow, show (δ/L v) * (n*L v) = n*δ by field_simp, ← mul_sub]
      cases v with
      | finite v => exact p v hv
      | infinite v => exact q v
  let := finite_active s
  let := Fintype.ofFinite {v // active s v}
  choose Z hz using fun v : {v // active s v} ↦ c v v.property
  have bad := h _ (tn.pow n) ((basic_int.mp ti).pow n) (Finset.univ.biUnion Z) s w
    (fun v hv ↦ (hz ⟨v,hv⟩).mono (Finset.subset_biUnion_of_mem Z (Finset.mem_univ _)))
  rw [show w = _ - d from rfl,map_sub,map_smul,smul_eq_mul,sub_nonpos, ← le_div_iff₀ g] at bad
  exact (Nat.cast_le.mpr (Nat.le_of_succ_le en)).not_gt (bad.trans_lt hN)

/-! ## Boosting patterns -/

variable {R : Type}

/-- Cost of copies of t at the configurations L. -/
def bill [Fintype I] (t : Ten E K) (G : TF Q K) (L : I → E → Q) :=
  ∑ i, G.real (t.push (L i))

structure Pattern [Finite P] [Fintype I] [Fintype R]
    (F : TF E K) (t : Ten E K) (Z : Finset (Ten E K))
    (U : Set (TF P K)) (w C : ℝ) (J M : ℕ)
    (i : P → Q) (L : I → E → Q) (A : R → E → Q) : Prop where
  pos : 0 < M
  card : Fintype.card I = M*J
  few : Fintype.card R ≤ M
  lower (G : TF Q K) : G.Modular → G.pull i ∈ U →
    M * (F.real t - 1) ≤ bill t G L + bill t G A
  upper (G : TestPoint P K w) :
    ∃ H : TF Q K, H.Triv ∧ H.pull i = G.F ∧
      (∀ j, Controls F Z (cap U (J:ℝ)⁻¹ 0 G.F) (H.pull (L j))) ∧
      bill t H A ≤ M * cap U 1 C G.F

def Boosts (F : TF E K) (t : Ten E K) (Z : Finset (Ten E K)) :=
  ∃ (P : Type) (_ : Finite P) (_ : Nonempty P)
    (w : ℝ) (_ : 0 < w) (G : TestPoint P K w),
    ∃ (U : Set (TF P K)), U ∈ 𝓝 G.F ∧
      ∃ C : ℝ, ∀ J : ℕ, 0 < J →
        ∃ (Q I R : Type) (_ : Finite Q) (_ : Fintype I) (_ : Fintype R)
          (M : ℕ) (i : P → Q) (L : I → E → Q) (A : R → E → Q),
          Pattern F t Z U w C J M i L A

section

variable [Fintype I]

def repeatTile (t : Ten E K) (L : I → E → Q) :=
  Ten.pi (fun j ↦ t.push (L j))

omit [NumberField K] [Places K] in
lemma repeat_nz (ht : t.NZ) (L : I → E → Q) : (repeatTile t L).NZ :=
  (Ten.pi_nz _).mpr (fun _ ↦ ht)

omit [NumberField K] [Places K] in
lemma repeat_int (ht : t.Integral) (L : I → E → Q) : (repeatTile t L).Integral :=
  .pi (fun _ ↦ ht)

omit [NumberField K] [Places K] in
lemma repeat_bill (ht : t.NZ) (L : I → E → Q) (G : TF Q K) :
    G.real (repeatTile t L) = bill t G L := by
  rw [repeatTile, TF.real_pi _ (fun j ↦ t.push (L j)) (fun _ ↦ ht), finsum_eq_sum_of_fintype, bill]

variable [Fintype R] [Finite P] {U : Set (TF P K)} {w C : ℝ} {J M : ℕ}
  {i : P → Q} {L : I → E → Q} {A : R → E → Q} {s : Finset (FPlace K)}
  {a : Place K → ℝ}

lemma Pattern.package (p : Pattern F t Z U w C J M i L A)
    (hJ : 0 < J) (tn : t.NZ) (ti : t.Integral)
    (d : ℝ) (hd : 0 ≤ d) (tbound : ∀ v, VBound v t.val d)
    (h : ∀ v, active s v → Cut F Z t v (a v)) :
    Package s w (cap U (F.real t - 1) 0) (cap U (F.real t - 10) C)
      i M (repeatTile t L * repeatTile t A)
      ((Fintype.card I : ℝ) • a - (M:ℝ) • (fun _ ↦ d)) := by
  refine ⟨p.pos,(repeat_nz tn L).mul (repeat_nz tn A),
    (repeat_int ti L).mul (repeat_int ti A), fun G g _ ↦ ?_, fun v hv ↦ ?_⟩
  · unfold cap
    split
    · rw [G.real_mul (repeat_nz tn L) (repeat_nz tn A), repeat_bill tn, repeat_bill tn]
      exact p.lower G g ‹_›
    rw [mul_zero]
    exact g.triv.real_nonneg _
  · choose H tr pull ctl cheap using p.upper
    let m (G : TestPoint P K w) := cap U (J:ℝ)⁻¹ 0 G.F
    have hm G : 0 ≤ m G := by unfold m cap; split <;> positivity
    obtain ⟨r,hr,k⟩ := h v hv
    have vb : VBound v (repeatTile t A).val (M*d) :=
      (VBound.pi (t := fun j ↦ t.push (A j)) (fun _ ↦ tbound v)).mono (by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.few) hd)
    refine ⟨H,fun G ↦ m G*r, fun G ↦ ⟨tr G,pull G⟩, fun G ↦ mul_nonneg (hm G) hr,
      ((Split.pi (fun j ↦ split_push (k m _ hm (fun G ↦ ctl G j)))).mul
        (split_bound vb)).mono (fun G ↦ ?_)⟩
    rw [Pi.add_apply,repeat_bill tn, Finset.sum_apply, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    refine (add_le_add le_rfl (add_le_add (cheap G) le_rfl)).trans (le_of_eq ?_)
    rw [p.card, Nat.cast_mul]
    simp only [m,cap,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs
    · field_simp
      ring
    · ring

end

theorem height_of_boosts (tr : F.Triv)
    (g : ∀ (t : Ten E K), t.NZ → ∀ Z, Boosts F t Z) :
    F.GlobalCondition := by
  refine height_of_tile tr (fun t tn ti Z s a h ↦ ?_)
  by_contra! bad
  obtain ⟨P,_,_,w,hw,G,U,hU,C,j⟩ := g t tn Z
  refine barrier (s := s) (h := F.real t) (C := C) G hw hU (fun B ↦ ?_)
  obtain ⟨d,hd,tb⟩ := uniform_bound ti
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 ((B + gross s (fun _ ↦ d))/gross s a))
  obtain ⟨j0,hJ⟩ := max_lt_iff.mp hJ
  obtain ⟨_,I,R,_,_,_,M,_,L,A,p⟩ := j J (Nat.cast_pos.mp j0)
  refine ⟨_,inferInstance,_,_,_,_,p.package (Nat.cast_pos.mp j0) tn ti d hd.le tb h,?_⟩
  rw [map_sub,map_smul,map_smul,p.card,Nat.cast_mul,smul_eq_mul,smul_eq_mul]
  have hm : (0:ℝ) < M := by exact_mod_cast p.pos
  linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ bad).mp hJ) hm]

/-! ## Reducing to finite offsets -/

omit [NumberField K] [Places K]

lemma Boosts.retract {f : E → P} {G : TF P K} {Y : Finset (Ten P K)}
    (h : Boosts G (t.push f) Y)
    (e : G.real (t.push f) = F.real t)
    (g : ∀ z ∈ Z, z.push f ∈ Y ∧ G.real (z.push f) = F.real z) :
    Boosts F t Z := by
  obtain ⟨_,_,_,_,w,_,_,u,C,k⟩ := h
  refine ⟨_,_,‹_›,_,w,_,_,u,C,fun J hJ ↦ ?_⟩
  obtain ⟨_,_,_,_,_,_,_,i,L,A,p⟩ := k J hJ
  refine ⟨_,_,_,‹_›,_,_,_,i,(fun j ↦ L j ∘ f),(fun j ↦ A j ∘ f),
    p.pos,p.card,p.few,fun H m n ↦ ?_,fun H ↦ ?_⟩
  · simpa only [e,bill,Ten.push_push] using! p.lower H m n
  · obtain ⟨_,m,n,c,b⟩ := p.upper H
    refine ⟨_,m,n,fun j z hz ↦ ?_, by simpa only [bill,Ten.push_push] using! b⟩
    have h := c j _ (g z hz).1
    rw [TF.pull_real, Ten.push_push, (g z hz).2] at h
    exact h

def Detects (F : TF P K) (t : Ten P K) :=
  ∃ (Z : Finset (Ten P K)) (δ : ℝ), 0 < δ ∧
    ∀ G : TF P K, G.Modular →
      (∀ z ∈ Z, G.real z ≤ F.real z + δ) →
      (∀ x y, |G.dist x y - F.dist x y| ≤ δ) →
      F.real t - 1 ≤ G.real t

lemma boost_finite [Dist E] [Nonempty E] (h : MinFlat F)
    (g : ∀ (U : Type) [Fintype U] [Nonempty U] (o : U → E) (t : Ten U K),
      Detects (F.pull o) t → ∀ Z, Boosts (F.pull o) t Z) :
    Boosts F t Z := by
  classical
  obtain ⟨A,B,δ,d,k⟩ := h.tests t (sub_one_lt _)
  let S := insert t (A ∪ Z)
  let T := insert Classical.ofNonempty B ∪ S.biUnion (fun z ↦ z.support)
  let dflt : T := ⟨Classical.ofNonempty,by simp [T]⟩
  let : Nonempty (↥T) := ⟨dflt⟩
  let f (x : E) : T := if h : x ∈ T then ⟨x,h⟩ else dflt
  let G := F.pull ((↑) : T → E)
  have p (z) (hz : z ∈ S) : G.real (z.push f) = F.real z := by
    rw [TF.pull_real,Ten.push_push,z.push_congr (g := id), Ten.push_id]
    intro x hx
    simp [f, (show x ∈ T from Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨z,hz,hx⟩))]
  have et := p t (by simp [S])
  let Y := S.image (fun z ↦ z.push f)
  have y z (hz : z ∈ S) : z.push f ∈ Y := Finset.mem_image_of_mem _ hz
  refine Boosts.retract (g _ _ _ ?_ Y) et
    (fun z hz ↦ ⟨y _ (by simp [S,hz]),p _ (by simp [S,hz])⟩)
  refine ⟨Y,δ,d,fun H m c l ↦ ?_⟩
  rw [et]
  refine (k _ (m.pull f) (fun z hz ↦ ?_) (fun x hx y hy ↦ ?_)).le
  · have zS : z ∈ S := by simp [S,hz]
    rw [← p z zS]
    exact c _ (y z zS)
  · have ef (x) (hx : x ∈ B) : (f x).val = x := by simp [f,T,hx]
    simpa only [TF.pull_dist,h.dist _ _,ef x hx, ef y hy] using l (f x) (f y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

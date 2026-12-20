module
public import OAI.NumberTheory.BSD.C02.Fiscal.Quote
public import OAI.NumberTheory.BSD.C02.Rot.Convex.API
import OAI.NumberTheory.BSD.C02.Fiscal.Compiler
import OAI.NumberTheory.BSD.C02.Fiscal.Budget
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Extending to all places

Given agreement at the nonarchimedean places, the archimedean cost
yields a full system. In particular we establish the entrywise fee
bound (showing solvency), and product formula, via comparison on
the same integral tensors, eventually nonvanishing.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open RankCircuits hiding Config
open Config Filter

variable {F : NF} {α : Type} {x : Spec F α}

namespace Board
variable (B : Board F α)

def total (d : Ix) (i : B.X d) := ∑ᶠ a, B.T d i a

variable [Finite α]

lemma total_integral (d : Ix) (i : B.X d) : IsIntegral ℤ (B.total d i) := by
  let := Fintype.ofFinite α
  rw [total,finsum_eq_sum_of_fintype]
  exact IsIntegral.sum _ fun _ _ => B.integral ..

lemma map_total {L : Type} [Field L] (σ : F →+* L) (d : Ix) (i : B.X d) :
    σ (B.total d i) = ∑ᶠ a, σ (B.T d i a) := by
  let := Fintype.ofFinite α
  simp only [total,finsum_eq_sum_of_fintype,map_sum]

end Board

variable {B : Board F α} {u : Reading B}

namespace Reading
variable (R : Rot.PF F) (r : Reading B)

def cold (d : Ix) := coldQuote R (B.loc d) (r.w d) (B.total d)
def fin (v : F.Pl) (d : Ix) := finQuote R d.t v (B.loc d) (r.w d) (B.total d)
def arch (σ : Arch F) (d : Ix) := archQuote R d.t σ (B.loc d) (r.w d) (B.total d)

lemma cold_eq (d : Ix) :
    r.cold R d = readPrice R.cold.price (r.device (.id F) d) := rfl

variable [Finite α]

lemma fin_eq (v : F.Pl) (d : Ix) :
    r.fin R v d = (R.fin d.t v).avg (fun i => readPrice (R.hot d.t v i).price (r.device v.2 d)) := by
  unfold fin finQuote
  rw [show v.2 ∘ B.total d = fun i => ∑ᶠ a, v.2 (B.T d i a) from funext (B.map_total v.2 d)]
  rfl

lemma total_eq (σ : Arch F) (d : Ix) :
    (r.roll σ d).total = light d.t (r.w d) (σ ∘ B.total d) := by
  let := Fintype.ofFinite α
  funext i
  simp [Post.total,light,B.map_total,finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma arch_eq (σ : Arch F) :
    r.arch R σ = rate R σ (r.roll σ) := by
  funext d
  unfold arch archQuote
  rw [← total_eq]
  rfl

lemma fits [Nonempty α] {σ : Arch F} (hr : 0 ≤ mint (r.roll σ)) {a : ℝ} :
    Fits R σ (mint (r.roll σ)) a ↔ Under (r.arch R σ) (fun _ => a) := by
  rw [arch_eq, fits_mint _ _ hr]

variable {r}

lemma Pays.bound {σ : Arch F} {e : ℝ} (h : r.Pays σ u e)
    (hne : ∀ᶠ d in tailF, B.total d ≠ 0) :
    Under (r.arch R σ) (fun d => u.cold R d + e) := by
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  filter_upwards [h hp, (Thin.const α).bound hp, B.thin.bound hp, hne] with d he hv hv' hd
  have hb i : Spot d.t (σ (B.total d i)) (u.w d i - r.w d i + (e + ε / 3 + vol d.t α)) := by
    rw [B.map_total, ← add_assoc, ← add_assoc]
    exact spot_finsum (he i)
  unfold cold
  refine le_trans (archQuote_le R d.t σ hd (u.score d) (r.score d) hb) ?_
  cash only [hv, hv']

end Reading

variable [Finite α] [Nonempty α]

lemma Ready.ne (R : Rot.PF F) {e : ℝ} (h : Ready u x e) (hx : x.Good) :
    ∀ᶠ d in tailF, B.total d ≠ 0 := by
  let σ : Arch F := F.field.val.toRingHom
  obtain ⟨r,hr,_⟩ := h.pay σ
  filter_upwards [eventually_total R σ (hr.nonneg hx)] with d hd
  rw [r.total_eq, ne_eq, light_eq_zero] at hd
  exact fun he => hd (by ext; simp [he])

variable {Q : QReport F} {R : Rot.PF F} (rel : Q.Rel R)
section
include rel

namespace Reading.Runs
variable {r : Reading B}

lemma cold_under (h : r.Runs x {0}) (hx : x.Valid) :
    Under (r.cold R) (fun _ => Q.cost .cold x) := by
  intro ε hε
  apply eventually_of
  filter_upwards [rel.cold hx hε] with M hm
  filter_upwards [hm] with t ht
  exact (abs_sub_le_iff.mp (ht _ (h _ ⟨M,t⟩))).1 |> sub_le_iff_le_add'.mp

lemma under_cold (h : r.Runs x (Set.Ici 0)) (hx : x.Valid) :
    Under (fun _ => Q.cost .cold x) (r.cold R) := by
  intro ε hε
  apply eventually_of
  filter_upwards [rel.lower hx hε] with M hm
  filter_upwards [hm] with t ht
  exact ht _ (h _ ⟨M,t⟩)

lemma fin_limit (h : r.Runs x {0}) (hx : x.Valid) (v : F.Pl) :
    Tendsto (r.fin R v) tailF (nhds (Q.cost (.fin v) x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_of ?_
  filter_upwards [rel.fin hx v (half_pos hε)] with M hm
  filter_upwards [hm] with t ht
  rw [Real.dist_eq, r.fin_eq]
  exact (ht _ (h _ ⟨M,t⟩)).trans_lt (half_lt_self hε)

end Reading.Runs

lemma pay_budget (σ : Arch F) (hx : x.Valid) :
    Budget R σ x (Q.cost .cold x + (fees F).total x) := by
  obtain ⟨_,_,h⟩ := runnable x
  obtain ⟨r,hr,hp⟩ := h.pay σ
  exact ⟨_,hr,(r.fits R (hr.nonneg hx.good)).mpr <|
    (hp.bound R (h.ne R hx.good)).trans ((h.base.cold_under rel hx).add (.refl _))⟩

lemma solvent : Solvent R := fun σ _ _ _ _ hx => ⟨_,pay_budget rel σ hx⟩

lemma ask_le (σ : Arch F) (hx : x.Valid) :
    ask R σ x ≤ Q.cost .cold x + (fees F).total x :=
  (pay_budget rel σ hx).bound hx.good

lemma fin_le (v : F.Pl) (hx : x.Valid) :
    Q.cost (.fin v) x ≤ Q.cost .cold x := by
  obtain ⟨B,u,h⟩ := runnable x
  have mid : Under (u.fin R v) (u.cold R) :=
    .of_eventually ((h.ne R hx.good).mono fun d hd =>
      finQuote_le R d.t v hd (B.total_integral d) (u.score d))
  exact Under.const_iff.mp ((Under.of_limit' (h.base.fin_limit rel hx v)).trans
    (mid.trans (h.base.cold_under rel hx)))

lemma pf_budget (hx : x.Valid) (s : Finset F.Pl) {b : Arch F → ℝ}
    (hb : ∀ σ, Budget R σ x (b σ)) :
    units s * Q.cost .cold x ≤ ∑ v ∈ s, Q.cost (.fin v) x + ∑ σ, b σ := by
  choose v hv hf using hb
  obtain ⟨B,u,h⟩ := runnable x
  obtain ⟨r,z,hr,hz,hb⟩ := h.balance s hv
  have mid : Under (fun d => units s * r.cold R d)
      (fun d => ∑ v ∈ s, u.fin R v d + ∑ σ, (z σ).arch R σ d) :=
    .of_eventually ((h.ne R hx.good).mono fun d hd =>
      quote_pf R d.t s hd (B.total_integral d) (u.score d) (fun σ => (z σ).score d) (hb d))
  have ha σ : Under ((z σ).arch R σ) (fun _ => b σ) := by
    have hn := (hv σ).nonneg hx.good
    apply ((z σ).fits R (by rwa [hz])).mp
    rw [hz]; exact hf _
  exact Under.const_iff.mp (((hr.under_cold rel hx).const_mul (units_pos s).le).trans
    (mid.trans ((Under.sum fun v _ => Under.of_limit (h.base.fin_limit rel hx v)).add
      (Under.sum fun σ _ => ha σ))))

lemma pf (hx : x.Valid) (s : Finset F.Pl) :
    ∑ v ∈ s, (Q.cost .cold x - Q.cost (.fin v) x) ≤ ∑ σ, (ask R σ x - Q.cost .cold x) := by
  apply (to_pf ..).mp
  have : Nonempty (Arch F) := ⟨F.field.val.toRingHom⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < ε / Fintype.card (Arch F) := by positivity
  have h := pf_budget rel hx s (fun σ => ask_budget (solvent rel) σ hx hp)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity), ← add_assoc] at h
  exact h

lemma ask_eq (σ : Arch F) (hx : x.Valid) (he : (fees F).total x = 0) :
    ask R σ x = Q.cost .cold x := by
  have h (τ) := ask_le rel τ hx
  simp only [he,add_zero] at h
  by_contra ne
  have p := pf rel hx ∅
  rw [Finset.sum_empty] at p
  exact (Finset.sum_neg' (fun τ _ => sub_nonpos.mpr (h τ))
    ⟨σ,Finset.mem_univ _, sub_neg.mpr ((h σ).lt_of_ne ne)⟩).not_ge p

lemma ask_shift_eq [Rot.WarmConvexAPI] (σ : Arch F) (hx : x.Valid) (c : ℝ) :
    ask R σ (Config.shift c x) = ask R σ x := by
  refine ask_shift (solvent rel) σ hx c ⟨Q.cost .cold x + (fees F).total x, fun d => ?_⟩
  have h := ask_le rel σ ((valid_shift d).mpr hx)
  rw [Q.shift .cold hx] at h
  simpa [Fees.total,Config.shift] using h

end

def cost (Q : QReport F) (R : Rot.PF F) : Flavor F → Spec F α → ℝ
  | .arch σ => ask R σ
  | .cold => Q.cost .cold
  | .fin v => Q.cost (.fin v)

lemma cost_na {v : Flavor F} (hv : v.NA) :
    cost Q R v = Q.cost (α := α) v := by cases hv <;> rfl

variable [Rot.WarmConvexAPI]

def costs (rel : Q.Rel R) : Costs (.cash F) scene F where
  cost := cost Q R
  nonneg v _ hx := by
    cases v
    · exact Q.nonneg .cold hx
    · exact Q.nonneg .fin hx
    · exact ask_nonneg (solvent rel) _ hx
  prod v _ _ hx hy := by
    cases v
    · exact Q.prod .cold hx hy
    · exact Q.prod .fin hx hy
    · exact ask_prod (solvent rel) _ hx hy
  pull v _ hx e := by
    cases v
    · exact Q.pull .cold hx e
    · exact Q.pull .fin hx e
    · exact ask_pull (solvent rel) _ hx e
  mono v _ _ hx hy := by
    cases v
    · exact Q.mono .cold hx hy
    · exact Q.mono .fin hx hy
    · exact ask_mono (solvent rel) _ hx hy
  free v _ hx _ _ _ h := by
    cases v
    · exact Q.free .cold hx h
    · exact Q.free .fin hx h
    · exact ask_free (solvent rel) _ hx h
  shift v _ hx c := by
    cases v
    · exact Q.shift .cold hx c
    · exact Q.shift .fin hx c
    · exact ask_shift_eq rel _ hx c
  convex v _ _ _ hx hy _ ht hz := by
    cases v
    · exact Q.convex .cold hx hy ht hz
    · exact Q.convex .fin hx hy ht hz
    · exact ask_convex (solvent rel) _ hx hy ht hz
  move v _ _ _ _ h _ _ hx := by
    cases v
    · exact Q.move .cold h hx
    · exact Q.move .fin h hx
    · exact ask_move (solvent rel) _ h hx
  pair v α _ _ _ _ _ h := by
    cases v
    · exact Q.pair .cold α h
    · exact Q.pair .fin α h
    · exact (ask_eq rel _ valid_id.record (by simp [Fees.total])).trans (Q.pair .cold α h)
  diag v α _ _ a _ hs := by
    cases v
    · exact Q.diag .cold α a hs
    · exact Q.diag .fin α a hs
    · refine (ask_eq rel _ ?_ (by simp [Fees.total])).trans (Q.diag .cold α a hs)
      classical
      obtain ⟨p,hp⟩ := hs
      rw [← Finset.add_sum_erase _ _ hp]
      exact valid_id.add (by simp)
  copy hv _ hx a _ _ hs hr _ _ h := by rw [cost_na hv]; exact Q.copy hv hx a hs hr h
  held_sensor hv _ hx _ hz h := by rw [cost_na hv]; exact Q.held_sensor hv hx hz h
  mask_zero hv _ hx b f c := by rw [cost_na hv]; exact Q.mask_zero hv hx b f c
  collapsed hv _ hx q _ h := by rw [cost_na hv]; exact Q.collapsed hv hx q h
  scale hx _ ht := Q.scale hx ht
  arch_held hx _ hz h _ _ hβ hb := ask_held (solvent rel) _ hx hz h hβ hb
  fees := fees F
  fin_le hx v := fin_le rel v hx
  arch_le hx σ := ask_le rel σ hx
  pf hx s := pf rel hx s
  cert hd c _ hε := ask_cert R _ hd c hε

public theorem extensionProof : Extension where
  extend h :=
    ⟨costs h, fun σ _ _ _ _ T hT => ask_sharp (solvent h) σ T hT,
      fun hv x => congrFun (cost_na hv) x⟩

end OAI.NumberTheory.BSD.C02.Mill.Sun

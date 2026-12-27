module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Device
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ImplSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic

/-!
# Funding product-formula estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Flat Filter Topology

namespace PF

variable {F : Type} [Field F] [NumberField F] [Places F]
    {Λ : Type} [Finite Λ]

/-- One-sided upper slope budget along a Factor path. -/
def Pays (x B : ℝ) (f : ℝ → Factor Point F Λ) : Prop :=
  ∀ D, B < D → ∀ᶠ r in 𝓝[>] (0:ℝ), (f r).price (supply F).geo ≤ ↑(x + r*D)

namespace Pays

variable {x a b : ℝ} {f g : ℝ → Factor Point F Λ}

lemma mono (h : Pays x a f) (e : a ≤ b) : Pays x b f :=
  fun _ hb => h _ (e.trans_lt hb)

lemma of_le (h : Pays x a g) (e : ∀ᶠ r in 𝓝[>] (0:ℝ),
    (f r).price (supply F).geo ≤ (g r).price (supply F).geo) :
    Pays x a f :=
  fun _ ha => (e.and (h _ ha)).mono fun _ h => h.1.trans h.2

lemma of_exact (h : ∀ᶠ r in 𝓝[>] (0:ℝ), (f r).price (supply F).geo ≤ ↑(x+r*a)) :
    Pays x a f := by
  intro D hd
  filter_upwards [self_mem_nhdsWithin, h] with r hr h
  exact h.trans (EReal.coe_le_coe_iff.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.le (le_of_lt hr))))

lemma add (hf : Pays x a f) (hg : Pays x b g) {h : ℝ → Factor Point F Λ}
    (e : ∀ r : ℝ, Factor.Interp (1/2) (f (2*r)) (g (2*r)) (h r)) :
    Pays x (a+b) h := by
  have ht : Tendsto (fun r => 2*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_nhdsWithin_iff.mp (tendsto_id (x:=𝓝[>] (0:ℝ)))).1.const_mul 2
    · filter_upwards [self_mem_nhdsWithin] using fun _ hr => mul_pos (show (0:ℝ) < 2 by norm_num) hr
  intro D hd
  filter_upwards [ht.eventually (hf (a+(D-(a+b))/2) (by linarith)),
      ht.eventually (hg (b+(D-(a+b))/2) (by linarith))] with r h1 h2
  apply ((e r).price_le (supply F).geo_realizes (by constructor <;> norm_num)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 ?_) (mul_le_mul_of_nonneg_left h2 ?_)).trans_eq
  · rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring
  all_goals rw [EReal.coe_nonneg]; norm_num

lemma of_chord {r : ℝ} (hr : 0 < r)
    (h₀ : (f 0).price (supply F).geo ≤ (x:EReal))
    (h₁ : (f r).price (supply F).geo ≤ ↑(x+r*a))
    (h : ∀ s, Factor.Interp (s/r) (f 0) (f r) (f s)) :
    Pays x a f := by
  apply of_exact
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  have hd : s/r ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hs.1.le hr.le,(div_le_one hr).mpr hs.2⟩
  apply ((h s).price_le (supply F).geo_realizes hd).trans
  apply (add_le_add
    (mul_le_mul_of_nonneg_left h₀ (EReal.coe_nonneg.mpr (sub_nonneg.mpr hd.2)))
    (mul_le_mul_of_nonneg_left h₁ (EReal.coe_nonneg.mpr hd.1))).trans_eq
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  field_simp
  ring

end Pays

/-- Gauged price equivalence (tested over both geometric and local readers). -/
def Equivalent (t : Temp) (A B : Factor Point F Λ) : Prop :=
  ∀ {K : Type} [Field K] {ι : F →+* K} {p : TF Point K}, Reader t p ι →
    Factor.EqualRate p (Factor.mapCoeff ι A) (Factor.mapCoeff ι B)

omit [NumberField F] [Places F] [Finite Λ] in
lemma map_id (A : Factor Point F Λ) :
    Factor.mapCoeff (RingHom.id F) A = A := by
  cases A; rw [Factor.mapCoeff_of]; rfl

namespace Equivalent

variable {t : Temp} {A B A' B' : Factor Point F Λ}

lemma refl (t : Temp) (A : Factor Point F Λ) : Equivalent t A A :=
  fun _ => .refl _ _

lemma trans (h : Equivalent t A B) (k : Equivalent t B A') : Equivalent t A A' :=
  fun r => (h r).trans (k r)

lemma mul (h : Equivalent t A B) (k : Equivalent t A' B') :
    Equivalent t (A*A') (B*B') := by
  intro _ _ _ _ r
  rw [map_mul,map_mul]
  exact (h r).mul (k r)

lemma geo (h : Equivalent t A B) : Factor.EqualRate (supply F).geo A B := by
  simpa [map_id] using h (Reader.geo t)

end Equivalent

/-- Sector representative with linear variation paying arch penalties. -/
structure Ledger (F : Type) [Field F] [NumberField F] [Places F]
    (Λ : Type) (t : Temp) where
  I : Type
  entry : Λ → I → F
  basic : ∀ᶠ v in cofinite, ∀ l, BasicAt v (entry l)
  L : ℝ → Layout Point I
  point : ∀ r, (L r).fmt = (L 0).fmt
  pen : I → IPlace F → ℝ
  sep : ∀ σ, (L 0).fmt.ASep (fun i => pen i σ)
  line : ∀ r i, (L r).score i = (L 0).score i + r * (arch (pen i)/(t:ℝ))
  fits : ∀ l, Fits (entry l) pen 1

variable {t : Temp}

namespace Ledger
omit [Finite Λ]

def path (D : Ledger F Λ t) (r : ℝ) : Factor Point F Λ :=
  .of (D.L r) D.entry

def prod (D E : Ledger F Λ t) : Ledger F Λ t where
  I := D.I × E.I
  entry l i := D.entry l i.1 * E.entry l i.2
  basic := by
    filter_upwards [D.basic,E.basic] with _ h g l using (h l).prod (g l)
  L r := (D.L r).prod (E.L r)
  point r := by simp only [Layout.prod_fmt]; rw [D.point r,E.point r]
  pen i := D.pen i.1 + E.pen i.2
  sep σ := ((D.sep σ).comp _ Format.morph_fst).add ((E.sep σ).comp _ Format.morph_snd)
  line r i := by
    simp only [Layout.prod_score, map_add]
    rw [D.line r, E.line r]
    ring
  fits l := (D.fits l).prod (E.fits l)

theorem path_prod (D E : Ledger F Λ t) (r : ℝ) :
    (D.prod E).path r = D.path r * E.path r := (Factor.of_mul ..).symm

theorem interp (D : Ledger F Λ t) (a b c u : ℝ) (h : c = (1-u)*a + u*b) :
    Factor.Interp u (D.path a) (D.path b) (D.path c) := by
  refine .of ?_ _
  rw [← Layout.map_id (D.L a), ← Layout.map_id (D.L b), ← Layout.map_id (D.L c)]
  refine Layout.interp_map ((D.point _).trans (D.point _).symm)
    ((D.point _).trans (D.point _).symm) (fun _ => Step.refl ..) (fun _ => ?_)
  rw [D.line a, D.line b, D.line c, h]; ring

end Ledger

/-- An observation Factor `A` is funded in background `C` with total starting price
`x`, allowance `B`. This composes for fixed total Factor (varying only which part
we call observation). -/
def Funded (t : Temp) (A C : Factor Point F Λ) (x B : ℝ) : Prop :=
  ∃ D : Ledger F Λ t, Equivalent t A (D.path 0) ∧ Pays x B (fun r => C * D.path r)

namespace Funded

variable {A C : Factor Point F Λ} {x a b : ℝ}

lemma mono (h : Funded t A C x a) (e : a ≤ b) : Funded t A C x b := by
  obtain ⟨D,h,p⟩ := h; exact ⟨D,h,p.mono e⟩

lemma subst {A' : Factor Point F Λ} (e : Equivalent t A A') (h : Funded t A' C x a) :
    Funded t A C x a := by
  obtain ⟨D,h,p⟩ := h
  exact ⟨D,e.trans h,p⟩

lemma mul {B : Factor Point F Λ}
    (h : Funded t A (C*B) x a) (k : Funded t B (C*A) x b) : Funded t (A*B) C x (a+b) := by
  obtain ⟨D,h,p⟩ := h
  obtain ⟨E,k,q⟩ := k
  refine ⟨D.prod E, by rw [Ledger.path_prod]; exact h.mul k, ?_⟩
  have p' : Pays x a (fun r => C * (D.path r * E.path 0)) := by
    refine p.of_le (Eventually.of_forall fun _ => ?_)
    rw [← mul_assoc, ← k.geo, mul_right_comm]
  have q' : Pays x b (fun r => C * (D.path 0 * E.path r)) := by
    refine q.of_le (Eventually.of_forall fun _ => ?_)
    rw [← mul_assoc, ← ((h.geo.left C).right _).here]
  apply p'.add q'
  intro r
  rw [Ledger.path_prod]
  exact .mul (.refl _ _) (.mul (D.interp _ _ _ _ (by ring)) (E.interp _ _ _ _ (by ring)))

/-- Passive factors. -/
lemma static {I : Type} (L : Layout Point I) (f : Λ → I → F)
    (hb : ∀ᶠ v in cofinite, ∀ l, BasicAt v (f l))
    (hf : ∀ l, Fits (f l) (fun _ _ => 0) 1)
    (hx : (C * Factor.of L f).price (supply F).geo ≤ (x:EReal)) :
    Funded t (Factor.of L f) C x 0 := by
  let D : Ledger F Λ t :=
    ⟨_,f,hb,fun _ => L,fun _ => rfl,fun _ _ => 0,
      fun _ => Format.ASep.const _,fun _ _ => by simp,hf⟩
  refine ⟨D,Equivalent.refl _ _,Pays.of_exact (Eventually.of_forall fun r => ?_)⟩
  rw [mul_zero,add_zero]
  exact hx

lemma record {I : Type} (y : Point) (f : Λ → I)
    (hx : (C * Factor.record y f).price (supply F).geo ≤ (x:EReal)) :
    Funded t (Factor.record y f) C x 0 := by
  classical
  rw [Factor.record_def] at hx ⊢
  refine static _ _ (Eventually.of_forall fun v _ _ => by dsimp only; split <;> simp) ?_ hx
  intro l
  apply fit
  intro σ s
  simp
  split <;> simp

lemma cash (y : ℝ) (hx : (C * Factor.cash y).price (supply F).geo ≤ (x:EReal)) :
    Funded t (Factor.cash y) C x 0 := by
  refine static _ _ (Eventually.of_forall fun v _ _ => by simp) ?_ hx
  intro _ σ
  apply Total.finite <;> simp

lemma one (hx : C.price (supply F).geo ≤ (x:EReal)) :
    Funded t 1 C x 0 := by simpa using cash (C:=C) (t:=t) (x:=x) 0 (by simpa)

lemma multiset {ι : Type*} (T : ι → Factor Point F Λ) (s : Multiset ι)
    (B : ι → Multiset ι → ℝ)
    (hx : (C * (s.map T).prod).price (supply F).geo ≤ (x:EReal))
    (h : ∀ i u, i ::ₘ u = s → Funded t (T i) (C * (u.map T).prod) x (B i u)) :
    Funded t (s.map T).prod C x (markSum s B) := by
  induction s using Multiset.induction_on generalizing C B with
  | empty => simpa using one (t:=t) (C:=C) (x:=x) (by simpa using hx)
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons, ← mul_assoc] at hx ⊢
    rw [markSum_cons]
    refine (h i s rfl).mul (ih _ hx ?_)
    intro j u eu
    subst s
    simpa [mul_assoc] using h j (i ::ₘ u) (Multiset.cons_swap ..)

variable [Nonempty Λ]

lemma cap (g : Funded t A 1 x a)
    (s : Finset (FPlace F))
    {y : ∀ v, (supply F).Ω v t → ℝ} (hy : ∀ v, Dom (y v))
    (hxy : ∀ v, (supply F).mean v t (y v) ≤ x)
    (hx : x ≤ A.price (supply F).geo)
    (hl : ∀ v i, A.price (here v t i) ≤ y v i) :
    ∑ v ∈ s, wf v * (x - (supply F).mean v t (y v)) ≤
      a + Real.log (Nat.card Λ) / t := by
  classical
  obtain ⟨D,e,g⟩ := g
  rw [e.geo.here, Ledger.path, Factor.price_of] at hx
  rw [← sub_le_iff_le_add]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨r,hr,hb⟩ := (eventually_mem_nhdsWithin.and (g b hb)).exists
  simp only [one_mul, Ledger.path, Factor.price_of] at hb
  let fin := eventually_cofinite.mp D.basic
  rw [sub_le_iff_le_add]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_left (s₂ := fin.toFinset))
    (fun v _ _ => mul_nonneg (wf_pos v).le (sub_nonneg.mpr (hxy v)))).trans ?_
  refine array _ _ ?_ hy hx ?_ (Nat.cast_pos.mpr Nat.card_pos) (Fits.sum D.fits) D.sep hr
    (D.point _) (D.line _) hb
  · intro v hv
    apply BasicAt.sum
    by_contra h
    exact hv (Finset.mem_union_right _ (fin.mem_toFinset.mpr h))
  · intro v i
    specialize hl v i
    rwa [here, ← Factor.price_mapCoeff, (e (.loc v t i)).here,
      Factor.price_mapCoeff, Ledger.path, Factor.price_of] at hl

end Funded
end PF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

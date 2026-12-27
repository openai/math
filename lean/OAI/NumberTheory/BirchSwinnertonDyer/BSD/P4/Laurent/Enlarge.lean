module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MSplit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}


structure Enlargement (s t : Finset V) (a b : Pole V) : Prop where
  sub : s ⊆ t
  le : Covers t b a

namespace Enlargement

variable {s t u : Finset V} {a b z : Pole V}

@[refl] lemma refl (s : Finset V) (a : Pole V) : Enlargement s s a a :=
  ⟨subset_rfl,.refl ..⟩

lemma covers (h : Enlargement s t a b) (g : Covers s a z) : Covers t b z :=
  fun _ e => (g (fun x => e (h.sub x))).trans (h.le e)

lemma trans (h : Enlargement s t a b) (g : Enlargement t u b z) : Enlargement s u a z :=
  ⟨h.sub.trans g.sub,g.covers h.le⟩

end Enlargement

section

variable (X : Wide V C) {s t : Finset V} (h : s ⊆ t)

def keep : X.LA s ⟶ X.LA t :=
  σdesc fun v => σι (X.areas t) ⟨v,h v.2⟩

def forget : X.LA t ⟶ X.LA s :=
  σlift fun v => σπ (X.areas t) ⟨v,h v.2⟩

@[reassoc (attr := simp)] lemma σι_keep (v : s) :
    σι _ v ≫ keep X h = σι (X.areas t) ⟨v,h v.2⟩ :=
  σι_desc ..

@[reassoc (attr := simp)] lemma forget_σπ (v : s) :
    forget X h ≫ σπ _ v = σπ (X.areas t) ⟨v,h v.2⟩ :=
  lift_σπ ..

@[reassoc (attr := simp)] lemma keep_forget : keep X h ≫ forget X h = 𝟙 _ :=
  σι_ext fun v => σπ_ext fun w => by
    by_cases e : v = w
    · subst v; simp
    · simp [e,show v.val ≠ w.val from mt Subtype.ext e]

@[reassoc (attr := simp)] lemma σι_forget {v : t} (hv : v.1 ∈ s) :
    σι _ v ≫ forget X h = σι (X.areas s) ⟨v,hv⟩ := by
  rw [← σι_keep X h ⟨v,hv⟩,Category.assoc,keep_forget,Category.comp_id]

@[reassoc (attr := simp)] lemma σι_forget_zero {v : t} (hv : v.1 ∉ s) :
    σι _ v ≫ forget X h = 0 :=
  σπ_ext fun w => by
    rw [Category.assoc,forget_σπ,Limits.zero_comp]
    apply σι_σπ_ne; rintro rfl; exact hv w.2

@[reassoc (attr := simp)] lemma keep_σπ {v : t} (hv : v.1 ∈ s) :
    keep X h ≫ σπ _ v = σπ (X.areas s) ⟨v,hv⟩ := by
  rw [← forget_σπ X h ⟨v,hv⟩,keep_forget_assoc]

@[reassoc (attr := simp)] lemma keep_σπ_zero {v : t} (hv : v.1 ∉ s) :
    keep X h ≫ σπ _ v = 0 :=
  σι_ext fun w => by
    rw [σι_keep_assoc,Limits.comp_zero]
    apply σι_σπ_ne; rintro rfl; exact hv w.2

lemma keep_level : (keep X h).LevelId :=
  fun y x => σι_level (X.areas t) ⟨x.1,h x.1.2⟩ y x.2

lemma forget_level : (forget X h).LevelId :=
  fun y x => σπ_level (X.areas t) ⟨y.1,h y.1.2⟩ y.2 x

lemma keep_drop : (keep X h).Drop 0 := (keep_level X h).drop
lemma forget_drop : (forget X h).Drop 0 := (forget_level X h).drop
end

namespace Model
section

variable {X : Wide V C} {c : X.Coords} {s t : Finset V} {a b z : Pole V}
  (M : Model c s a) (N : Model c t b) {U : C}


def enlarge (h : Enlargement s t a b) : M.Γ ⟶ N.Γ :=
  M.desc fun hz g => N.embed hz (h.covers g)

@[reassoc (attr := simp)] lemma embed_enlarge (h : Enlargement s t a b)
    (hz : X.High z) (g : Covers s a z) :
    M.embed hz g ≫ M.enlarge N h = N.embed hz (h.covers g) :=
  M.embed_desc (fun hz g => N.embed hz (h.covers g))
    (fun _ _ _ _ _ => N.inc_embed ..) hz g

@[reassoc (attr := simp)] lemma enlarge_exp (h : Enlargement s t a b) (v : V) :
    M.enlarge N h ≫ N.exp v = M.exp v :=
  M.embed_ext (by simp)

@[reassoc (attr := simp)] lemma enlarge_read (h : Enlargement s t a b)
    {v} (hv : v ∉ t) {k} (l : ℝ) (hk : k ≤ -b v) :
    M.enlarge N h ≫ N.read hv l hk =
    M.read (fun x => hv (h.sub x)) l (hk.trans (neg_le_neg (h.le hv))) :=
  M.embed_ext (by simp)

@[simp] lemma enlarge_refl : M.enlarge M (.refl ..) = 𝟙 _ :=
  M.embed_ext (by simp)

@[reassoc] lemma enlarge_trans {u} (L : Model c u z)
    (h : Enlargement s t a b) (g : Enlargement t u b z) :
    M.enlarge N h ≫ N.enlarge L g = M.enlarge L (h.trans g) :=
  M.embed_ext (by simp)

/-- The obvious left inverse, without any bound assumption. -/
def shrink (h : s ⊆ t) : N.Γ ⟶ M.Γ :=
  N.incl ≫ Laurent.forget X h ≫ M.ret

@[reassoc (attr := simp)] lemma enlarge_forget (h : Enlargement s t a b) :
    M.enlarge N h ≫ N.incl ≫ Laurent.forget X h.sub = M.incl :=
  σπ_ext (by simp)

@[reassoc (attr := simp)] lemma enlarge_shrink (h : Enlargement s t a b) :
    M.enlarge N h ≫ M.shrink N h.sub = 𝟙 _ := by simp [shrink]

instance (h : Enlargement s t a b) : Mono (M.enlarge N h) :=
  (show SplitMono (M.enlarge N h) from ⟨_,M.enlarge_shrink N h⟩).mono

lemma enlarge_same (L : Model c s b) (h : Enlargement s s a b) :
    M.enlarge L h = M.actΓ L (𝟙 X) := by
  obtain ⟨v,_⟩ := M.nonempty
  rw [← cancel_mono (L.exp v),M.enlarge_exp,M.actΓ_exp L (.id _ h.le)]
  simp

lemma enlarge_fringe (h : Enlargement s t a b) {d : ℤ} (hM : M.H ≤ d)
    (hk : ∀ v ∈ t, v ∉ s → a v ≤ d) :
    (M.enlarge N h).Fringe d := by
  have hd := M.pos.trans_le hM
  refine M.fringe_Γ hd (fun n hn => ?_)
  have p : (M.enlarge N h ≫ N.incl).Allows n n := by
    refine DSeq.Hom.Allows.of_σπ fun v => ?_
    rw [Category.assoc,incl_σπ,enlarge_exp]
    by_cases hv : v.val ∈ s
    · exact ((M.exp_fringe_mem hv).mono hM).low hn
    · exact (M.exp_fringe_notMem hv hd (hk _ v.2 hv)).low hn
  simpa using p.comp (N.ret_allows (hn.trans (neg_nonpos.mpr hd.le)))

lemma shrink_fringe (h : s ⊆ t) :
    (M.shrink N h).Fringe N.H :=
  N.fringe_Γ N.pos fun _ hn => (N.incl_allows hn).comp
    (((forget_drop X h).allows (by simp)).comp
      (M.ret_allows (hn.trans (neg_nonpos.mpr N.pos.le))))

/-! ## Characterization by global sections -/

def global (ξ : core U ⟶ M.Γ) : X.Global U where
  view v := (c.band v).col.symm (ξ ≫ M.exp v)
  exists_rep := by
    obtain ⟨z,hz,g,f,rfl⟩ := M.exists_embed ξ
    exact ⟨z,hz,f,funext fun v => (c.band v).col.injective (by simp [c.col_atBand])⟩

@[simp] lemma col_global (ξ : core U ⟶ M.Γ) (v : V) :
    (c.band v).col ((M.global ξ).view v) = ξ ≫ M.exp v :=
  AddEquiv.apply_symm_apply ..

lemma global_injective : Function.Injective (M.global (U:=U)) := by
  obtain ⟨v,_⟩ := M.nonempty
  intro _ _ e
  rw [← cancel_mono (M.exp v),← M.col_global,← M.col_global,e]

lemma global_embed (hz : X.High z) (g : Covers s a z) (f : U ⟶ X.E z) :
    M.global (coreMap f ≫ M.embed hz g) = .of hz f :=
  Global.ext fun v => (c.band v).col.injective (by simp [c.col_atBand])

lemma global_depth (ξ : core U ⟶ M.Γ) {v} (hv : v ∉ s) :
    ((M.global ξ).view v).Depth (-a v) := by
  obtain ⟨_,hz,g,f,rfl⟩ := M.exists_embed ξ
  rw [M.global_embed]
  exact (atBand_depth ..).mono (neg_le_neg (g hv))

lemma global_app (ξ : core U ⟶ M.Γ) {v} (hv : v ∉ s)
    {k} (hk : k ≤ -a v) (l : ℝ) :
    coreMap (((M.global ξ).view v).app ((M.global_depth ξ hv).mono hk) l) =
    ξ ≫ M.read hv l hk := by
  obtain ⟨_,hz,g,f,rfl⟩ := M.exists_embed ξ
  rw [Band.Local.congr_app ((congrArg (·.view v) (M.global_embed hz g f)).trans (Global.of_view ..)),
    atBand_app' _ _ _ (hk.trans (neg_le_neg (g hv)))]
  simp

lemma exists_global (x : X.Global U) (hx : ∀ v ∉ s, (x.view v).Depth (-a v)) :
    ∃ ξ, M.global ξ = x := by
  obtain ⟨p,_,hp⟩ := x.exists_bound
  obtain ⟨n,hn⟩ := (s.finite_toSet.image p).bddAbove
  let r := max (M.H:ℝ) n
  have hb := M.high_of_le (show (M.H:ℝ) ≤ r from le_max_left ..)
  have h : x.Bound (fill s a r) := by
    intro v
    by_cases hv : v ∈ s
    · rw [fill_mem _ _ _ hv]
      exact (hp v).mono (neg_le_neg ((hn ⟨v,hv,rfl⟩).trans (le_max_right ..)))
    · rw [fill_notMem _ _ _ hv]; exact hx v hv
  exact ⟨_,(M.global_embed hb (covers_fill ..) _).trans (x.app_of hb h)⟩

lemma global_enlarge (h : Enlargement s t a b) (ξ : core U ⟶ M.Γ) :
    N.global (ξ ≫ M.enlarge N h) = M.global ξ :=
  Global.ext fun v => (c.band v).col.injective (by simp)

lemma factor_enlarge (h : Enlargement s t a b) (ξ : core U ⟶ N.Γ)
    (hx : ∀ v ∉ s, ((N.global ξ).view v).Depth (-a v)) :
    ξ ≫ M.shrink N h.sub ≫ M.enlarge N h = ξ := by
  obtain ⟨η,e⟩ := M.exists_global _ hx
  rw [← M.global_enlarge N h] at e
  rw [← N.global_injective e]
  simp

end

namespace Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s t : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)}
  {N : ∀ i, Model (c i) (t i) (b i)}
  (hM : Tame T h u M) (hN : Tame T h u N)

include hM hN

lemma keep (e : ∀ i, s i ⊆ t i) : DSeq.Tame T u (fun i => keep (X i) (e i)) :=
  .level hM.LA hN.LA (fun _ => keep_level _ _)

lemma forget (e : ∀ i, s i ⊆ t i) : DSeq.Tame T u (fun i => Laurent.forget (X i) (e i)) :=
  .level hN.LA hM.LA (fun _ => forget_level _ _)

lemma shrink (e : ∀ i, s i ⊆ t i) :
    DSeq.Tame T u (fun i => (M i).shrink (N i) (e i)) :=
  hN.incl.comp ((hM.forget hN e).comp hM.ret)

lemma enlarge (e : ∀ i, Enlargement (s i) (t i) (a i) (b i)) :
    DSeq.Tame T u (fun i => (M i).enlarge (N i) (e i)) := by
  refine hM.of_embed hN.Γ ?_
  intro _ _ r p z mz hz g
  simp only [embed_enlarge]
  exact (hN.test r p).embed mz hz _

end Tame

/-! ## Estimates on the principal parts splittings -/

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}
  (M : Model c s a) (F : X.Frame) {k : s → ℤ}
  (e : M.Edge b k)

lemma principal_fringe : (M.principal k).Fringe M.H :=
  M.incl_fringe.comp (proj_drop ..).fringe

/-- Any section has the correct support estimate. -/
lemma principal_section_fringe (f : M.fronts k ⟶ M.Γ) (hf : f ≫ M.principal k = 𝟙 _) :
    f.Fringe (M.cost k) := by
  have p : (f ≫ M.incl).Fringe (M.cost k) := by
    refine DSeq.Hom.Fringe.of_support ?_
    intro y x g
    by_cases hy : M.before k y
    · have : (⟨y,hy⟩ : (M.fronts k).ι) = x := by
        by_contra h
        rw [principal, ← Category.assoc] at hf
        apply g
        simpa [-Category.assoc,h] using ent_congr hf ⟨y,hy⟩ x
      subst x; exact Or.inl le_rfl
    · exact Or.inr ⟨lt_of_lt_of_le x.2 (abs_le.mp (M.abs_le_cost _)).2,
          (abs_le.mp (M.abs_le_cost _)).1.trans (not_lt.mp hy)⟩
  simpa using p.comp (M.ret_fringe.mono M.H_le_cost)

lemma frontSplit_s_fringe : (M.frontSplit F e).s.Fringe (M.cost k) :=
  M.principal_section_fringe _ (M.frontSplit F e).s_p


lemma frontSplit_r_drop : (M.frontSplit F e).r.Drop 0 :=
  fun _ x _ => by simpa using M.Γ_nonpos x

lemma tailIn_fringe : (M.tailIn e).Fringe (M.cost k) :=
  DSeq.Hom.Fringe.of_support fun y _ _ => Or.inr
    ⟨M.cost_pos,(abs_le.mp (M.abs_le_cost _)).1.trans y.2⟩

lemma tailOut_fringe : (M.tailOut k).Fringe M.H :=
  (incl_drop ..).fringe.comp M.proj_fringe

lemma clearFront_fringe : (M.clearFront F e).Fringe (M.cost k) :=
  DSeq.Hom.Fringe.id.sub ((proj_drop ..).fringe.comp
    ((M.frontSplit_s_fringe F e).comp (M.incl_fringe.mono M.H_le_cost)))

lemma tailSplit_s_fringe : (M.tailSplit F e).s.Fringe (M.cost k) :=
  (M.sec_fringe.mono M.H_le_cost).comp
    ((M.clearFront_fringe F e).comp (proj_drop ..).fringe)

lemma tailSplit_r_fringe : (M.tailSplit F e).r.Fringe M.H :=
  (incl_drop ..).fringe.comp
    (M.ret_fringe.comp (M.frontSplit_r_drop F e).fringe)

end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Stalk

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {X Y Z : Sch R} {f : R →+* S} {g : R →+* T}

/-- Quasi-coherent ideal as rule on affine probes. -/
structure Idl (X : Sch R) where
  val {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : Ideal S
  nat {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (x : X.pt f) (i : S →+* T) (e : i.comp f = g) :
    (val x).map i = val (X.map i e x)

namespace Idl

variable {I J K : Idl X}

def st (I : Idl X) (p : X.scheme.left) : Ideal (X.stalk p) :=
  I.val (X.localPt p)

lemma ext_val (h : ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), I.val x = J.val x) : I = J := by
  cases I; cases J; congr; funext; apply h

instance : LE (Idl X) := ⟨fun I J => ∀ p, I.st p ≤ J.st p⟩

lemma val_mono (h : I ≤ J) (x : X.pt f) : I.val x ≤ J.val x := by
  have loc {S : Type} [CommRing S] {f : R →+* S} [IsLocalRing S] (x : X.pt f) : I.val x ≤ J.val x := by
    obtain ⟨i,e,m,_⟩ := Sch.exists_map_localPt_of_eq (x:=x) rfl
    rw [← m, ← nat, ← nat]
    exact Ideal.map_mono (h _)
  refine Ideal.le_of_localization_maximal (fun P _ => ?_)
  rw [nat _ _ _ rfl,nat _ _ _ rfl]
  exact loc _

instance : PartialOrder (Idl X) where
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g x := (h x).trans (g x)
  le_antisymm _ _ h g := ext_val fun x => (val_mono h x).antisymm (val_mono g x)

lemma ext (h : ∀ p, I.st p = J.st p) : I = J :=
  le_antisymm (fun p => (h p).le) (fun p => (h p).ge)

instance : SupSet (Idl X) :=
  ⟨fun s => ⟨fun x => ⨆ I ∈ s, val I x, fun x i e => by simp only [Ideal.map_iSup,nat _ _ _ e]⟩⟩

instance : CompleteLattice (Idl X) :=
  { completeLatticeOfSup (Idl X) (fun s =>
      ⟨fun _ h _ => le_iSup₂_of_le _ h le_rfl,
        fun _ h x => iSup₂_le fun _ g => h g x⟩) with
    top := ⟨fun _ => ⊤, fun _ _ _ => Ideal.map_top _⟩
    le_top _ := fun _ => le_top
    bot := ⟨fun _ => ⊥, by intros; simp⟩
    bot_le _ := fun _ => bot_le
    sup := fun I J => ⟨fun x => I.val x ⊔ J.val x,
      fun x i e => by rw [Ideal.map_sup,nat _ _ _ e,nat _ _ _ e]⟩
    le_sup_left _ _ := fun _ => le_sup_left
    le_sup_right _ _ := fun _ => le_sup_right
    sup_le _ _ _ h g := fun x => sup_le (h x) (g x) }

instance : Mul (Idl X) :=
  ⟨fun I J => ⟨fun x => I.val x * J.val x,fun x i e => by rw [Ideal.map_mul,nat _ _ _ e,nat _ _ _ e]⟩⟩

instance : CommMonoid (Idl X) where
  one := ⟨fun _ => 1,fun _ _ _ => by simp only [Ideal.one_eq_top,Ideal.map_top]⟩
  one_mul I := ext fun p => one_mul (I.st p)
  mul_one I := ext fun p => mul_one (I.st p)
  mul_comm I J := ext fun p => mul_comm (I.st p) (J.st p)
  mul_assoc I J K := ext fun p => mul_assoc (I.st p) (J.st p) (K.st p)
  npow n I := ⟨fun x => I.val x ^ n,fun x i e => by rw [Ideal.map_pow,nat _ _ _ e]⟩
  npow_zero I := ext fun p => pow_zero (I.st p)
  npow_succ n I := ext fun p => pow_succ (I.st p) n

lemma one_eq : (1 : Idl X) = ⊤ := ext fun _ => Ideal.one_eq_top

instance : MulLeftMono (Idl X) := ⟨fun _ _ _ h x => Ideal.mul_mono le_rfl (h x)⟩

def pull (I : Idl X) (u : Y ⟶ X) : Idl Y :=
  ⟨fun x => I.val (u.app _ x),fun x i e => by rw [nat _ _ _ e,u.naturality]⟩

lemma pull_mono (h : I ≤ J) (u : Y ⟶ X) : I.pull u ≤ J.pull u :=
  fun _ => val_mono h _

lemma pull_comp (I : Idl X) (u : Z ⟶ Y) (v : Y ⟶ X) :
    I.pull (u ≫ v) = (I.pull v).pull u := rfl

@[simp] lemma pull_id (I : Idl X) : I.pull (𝟙 _) = I := rfl

@[simp] lemma val_bot (x : X.pt f) : (⊥ : Idl X).val x = ⊥ := rfl
@[simp] lemma val_top (x : X.pt f) : (⊤ : Idl X).val x = ⊤ := rfl
@[simp] lemma val_one (x : X.pt f) : (1 : Idl X).val x = 1 := rfl

@[simp] lemma val_mul (I J : Idl X) (x : X.pt f) :
    (I * J).val x = I.val x * J.val x := rfl

@[simp] lemma val_pow (I : Idl X) (n : ℕ) (x : X.pt f) :
    (I ^ n).val x = I.val x ^ n := rfl

@[simp] lemma val_sup (I J : Idl X) (x : X.pt f) :
    (I ⊔ J).val x = I.val x ⊔ J.val x := rfl

@[simp] lemma val_prod {ι : Type*} (s : Finset ι) (I : ι → Idl X) (x : X.pt f) :
    (∏ i ∈ s, I i).val x = ∏ i ∈ s, (I i).val x :=
  map_prod (MonoidHom.mk ⟨fun I : Idl X => I.val x,rfl⟩ (fun _ _ => rfl)) I s

@[simp] lemma val_iSup {ι : Sort*} (I : ι → Idl X) (x : X.pt f) :
    (⨆ i, I i).val x = ⨆ i, (I i).val x := by
  change (⨆ J ∈ Set.range I, val J x) = _
  rw [iSup_range]

@[simp] lemma val_pull (I : Idl X) (u : Y ⟶ X) (y : Y.pt f) :
    (I.pull u).val y = I.val (u.app _ y) := rfl

@[simp] lemma st_bot (p) : (⊥ : Idl X).st p = ⊥ := rfl
@[simp] lemma st_top (p) : (⊤ : Idl X).st p = ⊤ := rfl
@[simp] lemma st_one (p) : (1 : Idl X).st p = 1 := rfl

@[simp] lemma st_mul (I J : Idl X) (p) :
    (I * J).st p = I.st p * J.st p := rfl

@[simp] lemma st_pow (I : Idl X) (n : ℕ) (p) :
    (I ^ n).st p = I.st p ^ n := rfl

@[simp] lemma st_sup (I J : Idl X) (p) :
    (I ⊔ J).st p = I.st p ⊔ J.st p := rfl

@[simp] lemma st_prod {ι : Type*} (s : Finset ι) (I : ι → Idl X) (p) :
    (∏ i ∈ s, I i).st p = ∏ i ∈ s, (I i).st p :=
  map_prod (MonoidHom.mk ⟨fun I : Idl X => I.st p,rfl⟩ (fun _ _ => rfl)) I s

@[simp] lemma st_iSup {ι : Sort*} (I : ι → Idl X) (p) :
    (⨆ i, I i).st p = ⨆ i, (I i).st p :=
  val_iSup I _

@[simp] lemma pull_bot (u : Y ⟶ X) : (⊥ : Idl X).pull u = ⊥ := rfl
@[simp] lemma pull_top (u : Y ⟶ X) : (⊤ : Idl X).pull u = ⊤ := rfl
@[simp] lemma pull_one (u : Y ⟶ X) : (1 : Idl X).pull u = 1 := rfl

@[simp] lemma pull_mul (I J : Idl X) (u : Y ⟶ X) :
    (I * J).pull u = I.pull u * J.pull u := rfl

@[simp] lemma pull_pow (I : Idl X) (n : ℕ) (u : Y ⟶ X) :
    (I ^ n).pull u = I.pull u ^ n := rfl

@[simp] lemma pull_sup (I J : Idl X) (u : Y ⟶ X) :
    (I ⊔ J).pull u = I.pull u ⊔ J.pull u := rfl

@[simp] lemma pull_prod {ι : Type*} (s : Finset ι) (I : ι → Idl X) (u : Y ⟶ X) :
    (∏ i ∈ s, I i).pull u = ∏ i ∈ s, (I i).pull u :=
  map_prod (MonoidHom.mk ⟨fun I : Idl X => I.pull u,rfl⟩ (fun _ _ => rfl)) I s

@[simp] lemma pull_iSup {ι : Sort*} (I : ι → Idl X) (u : Y ⟶ X) :
    (⨆ i, I i).pull u = ⨆ i, (I i).pull u :=
  ext_val fun x => by simp

lemma support (I : Idl X) [IsLocalRing S] (x : X.pt f) :
    I.val x ≠ ⊤ ↔ I.st (X.support x) ≠ ⊤ := by
  obtain ⟨i,e,h,_⟩ := Sch.exists_map_localPt_of_eq (x:=x) rfl
  exact (show ((I.st (X.support x)).map i) = I.val x from
    (I.nat _ i e).trans (by rw [h])) ▸ map_ne i

lemma germ (I : Idl X) (c : X.AffChart) {p} (hp : p ∈ c.opens) :
    (I.val c.pt).map (c.germ hp) = I.st p :=
  (I.nat _ _ (c.germ_a hp)).trans (by rw [c.map_germ]; rfl)

lemma res (I : Idl X) {p q} (h : p ⤳ q) :
    (I.st q).map (Sch.stalkRes h) = I.st p :=
  (I.nat _ _ (Sch.stalkRes h).comp_algebraMap).trans (congrArg I.val (Sch.map_stalkRes h))

end Idl

def im (u : Y ⟶ X) (q : Y.scheme.left) : X.scheme.left :=
  u.scheme.left q

lemma cont (u : Y ⟶ X) : Continuous (im u) := u.scheme.left.continuous

lemma im_comp (u : Z ⟶ Y) (v : Y ⟶ X) (r) :
    im (u ≫ v) r = im v (im u r) := by rw [im,Sch.scheme_comp]; rfl

lemma im_id (p : X.scheme.left) : im (𝟙 X) p = p := by rw [im,Sch.scheme_id]; rfl

def sm (u : Y ⟶ X) {q} {p} (e : im u q = p) : X.stalk p →ₐ[R] Y.stalk q :=
  u.stalkMap e

instance (u : Y ⟶ X) {q} {p} (e : im u q = p) : IsLocalHom (sm u e) := by
  exact ⟨(inferInstance : IsLocalHom (u.stalkMap e).toRingHom).1⟩

lemma sm_pt (u : Y ⟶ X) {q} {p} (e : im u q = p) :
    X.mapPts (sm u e) (X.localPt p) = u.onPts _ (Y.localPt q) :=
  u.map_stalkMap e

lemma sm_comp (u : Z ⟶ Y) (v : Y ⟶ X) {r q p}
    (a : im u r = q) (b : im v q = p) :
    sm (u ≫ v) (show im (u ≫ v) r = p by rw [im_comp,a,b]) =
      (sm u a).comp (sm v b) := by
  apply X.localPt_inj' p
  rw [sm_pt,← Sch.mapPts_mapPts,sm_pt,← Sch.NatHom.onPts_mapPts,sm_pt]
  rfl

lemma sm_id (p : X.scheme.left) : sm _ (im_id p) = .id _ _ := by
  apply X.localPt_inj' p
  rw [sm_pt,Sch.mapPts_id]
  rfl

lemma sm_open (u : Y ⟶ X) [IsOpenImmersion u.scheme.left]
    {q} {p} (e : im u q = p) :
    Function.Bijective (sm u e) :=
  u.stalkMap_bijective_of_open e

namespace Idl

lemma st_pull (I : Idl X) (u : Y ⟶ X) {q} {p} (e : im u q = p) :
    (I.pull u).st q = (I.st p).map (sm u e) :=
  ((I.nat _ _ (sm u e).comp_algebraMap).trans (congrArg I.val (sm_pt u e))).symm

def V (I : Idl X) : Set X.scheme.left :=
  {p | I.st p ≠ ⊤}

lemma mem (I : Idl X) (p) : p ∈ I.V ↔ I.st p ≠ ⊤ := Iff.rfl

lemma not_mem (I : Idl X) (p) : p ∉ I.V ↔ I.st p = ⊤ := not_ne_iff

lemma mem_pull (I : Idl X) (u : Y ⟶ X) (q) :
    q ∈ (I.pull u).V ↔ im u q ∈ I.V := by rw [mem,mem,I.st_pull u rfl,map_ne]

lemma anti {I J : Idl X} (h : I ≤ J) : J.V ⊆ I.V :=
  fun p n => ne_top_of_le_ne_top n (h p)

end Idl

section

variable {I J K : Ideal R}

def col (I J : Ideal R) : Ideal R := I.colon J

lemma mem_col {x} : x ∈ col I J ↔ ∀ y ∈ J, x * y ∈ I := Submodule.mem_colon

lemma col_span {x r} : r ∈ col I (Ideal.span {x}) ↔ r * x ∈ I :=
  Ideal.mem_colon_span_singleton

lemma le_col : K ≤ col I J ↔ K * J ≤ I := by
  rw [Ideal.mul_le]
  simp only [SetLike.le_def,mem_col]

lemma col_top : col I J = ⊤ ↔ J ≤ I := by
  rw [← top_le_iff,le_col,← Ideal.one_eq_top, one_mul]

lemma col_sup : col I (J ⊔ K) = col I J ⊓ col I K :=
  eq_of_forall_le_iff fun _ => by simp only [le_inf_iff,le_col, Ideal.mul_sup,sup_le_iff]

lemma map_col_localization [Algebra R S] (M : Submonoid R) [IsLocalization M S] (h : J.FG) :
    (col I J).map (algebraMap R S) = col (I.map (algebraMap R S)) (J.map (algebraMap R S)) := by
  induction J,h using Submodule.fg_induction with
  | sup _ _ _ _ e k => rw [col_sup,IsLocalization.map_inf M,e,k,Ideal.map_sup,col_sup]
  | singleton x =>
    apply Function.LeftInverse.injective (show Function.LeftInverse (Ideal.map (algebraMap R S))
      (Ideal.comap (algebraMap R S)) from IsLocalization.map_under M S)
    ext r
    rw [show R ∙ x = Ideal.span {x} from rfl, Ideal.mem_comap, Ideal.mem_comap,
        Ideal.map_span,Set.image_singleton,col_span,← map_mul]
    simp only [IsLocalization.algebraMap_mem_map_algebraMap_iff M,col_span,mul_assoc]

end

open IsLocalRing Filter Topology

section

variable (c : X.AffChart) {p : X.scheme.left}

lemma chart_noeth [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom] :
    IsNoetherianRing c.S := by
  let := c.a.toAlgebra
  have : Algebra.FiniteType R c.S := c.finiteType
  exact Algebra.FiniteType.isNoetherianRing R _

lemma germ_col (hp : p ∈ c.opens) (I J : Ideal c.S) (fg : J.FG) :
    (col I J).map (c.germ hp) = col (I.map (c.germ hp)) (J.map (c.germ hp)) := by
  let := (c.germ hp).toAlgebra
  have := c.stalk_isLocalization hp
  exact map_col_localization (c.prime hp).asIdeal.primeCompl fg

lemma germ_top (hp : p ∈ c.opens) (I : Ideal c.S) :
    I.map (c.germ hp) = ⊤ ↔ ¬ I ≤ (c.prime hp).asIdeal := by
  rw [← c.prime_germ]
  change _ ↔ ¬ I ≤ Ideal.comap _ (maximalIdeal _)
  rw [← Ideal.map_le_iff_le_comap]
  exact ⟨fun e le => Ideal.IsPrime.ne_top' (top_unique (e.ge.trans le)),
    fun h => not_ne_iff.mp (fun n => h (le_maximalIdeal n))⟩

lemma germ_le (hp : p ∈ c.opens) (I J : Ideal c.S) (fg : I.FG) :
    I.map (c.germ hp) ≤ J.map (c.germ hp) ↔ ¬ col J I ≤ (c.prime hp).asIdeal := by
  rw [← col_top,← germ_col _ _ _ _ fg,germ_top]

lemma germ_top_nhds {hp : p ∈ c.opens} {I : Ideal c.S} (e : I.map (c.germ hp) = ⊤) :
    ∀ᶠ q in 𝓝 p, ∃ hq : q ∈ c.opens, I.map (c.germ hq) = ⊤ := by
  rw [germ_top] at e
  have h : (X.probe c.pt) '' (PrimeSpectrum.zeroLocus (I : Set c.S))ᶜ ∈ 𝓝 p :=
    ((X.probe c.pt).isOpenEmbedding.isOpenMap _
    (PrimeSpectrum.isClosed_zeroLocus (I : Set c.S)).isOpen_compl).mem_nhds
      ⟨c.prime hp,e,c.probe_prime hp⟩
  filter_upwards [h, c.opens.isOpen.mem_nhds hp]
  rintro q ⟨r,hr,h⟩ hq
  exact ⟨hq,(germ_top _ _ _).mpr (by rw [c.prime_eq hq _ h]; exact hr)⟩

lemma germ_le_nhds {hp : p ∈ c.opens} {I J : Ideal c.S} (fg : I.FG)
    (e : I.map (c.germ hp) ≤ J.map (c.germ hp)) :
    ∀ᶠ q in 𝓝 p, ∃ hq : q ∈ c.opens, I.map (c.germ hq) ≤ J.map (c.germ hq) := by
  simp only [← col_top,← germ_col _ _ _ _ fg] at e ⊢
  exact germ_top_nhds _ e

end

lemma Idl.closed (I : Idl X) : IsClosed I.V := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun p hp => ?_)
  obtain ⟨c,h⟩ := X.exists_affChart p
  filter_upwards [germ_top_nhds c ((I.germ c h).trans ((I.not_mem _).mp hp))]
  rintro q ⟨hq,e⟩
  exact (I.not_mem _).mpr ((I.germ c hq).symm.trans e)

lemma compact (X : Sch R) [QuasiCompact X.scheme.hom] : IsCompact (Set.univ : Set X.scheme.left) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  exact isCompact_univ

lemma uniform [QuasiCompact X.scheme.hom] {α : Type*} [Nonempty α]
    (P : α → X.scheme.left → Prop) (loc : ∀ p, ∃ i, ∀ᶠ q in 𝓝 p, P i q)
    (dir : ∀ i j, ∃ k, ∀ p, P i p ∨ P j p → P k p) :
    ∃ i, ∀ p, P i p := by
  suffices ∃ i, ∀ p ∈ Set.univ, P i p by simpa
  refine (compact X).induction_on ?_ ?_ ?_ ?_
  · exact ⟨Classical.ofNonempty, by simp⟩
  · rintro _ _ e ⟨i,h⟩; exact ⟨i,fun _ m => h _ (e m)⟩
  · rintro _ _ ⟨i,h⟩ ⟨j,g⟩
    obtain ⟨k,r⟩ := dir i j
    exact ⟨k,fun p m => r _ (m.imp (h p) (g p))⟩
  · intro p _
    obtain ⟨i,h⟩ := loc p
    rw [nhdsWithin_univ]
    exact ⟨_,h,i,fun _ m => m⟩

def Patch (s : ∀ p : X.scheme.left, Ideal (X.stalk p)) : Prop :=
  ∀ p, ∃ c : X.AffChart, p ∈ c.opens ∧ ∃ I : Ideal c.S,
    ∀ q (hq : q ∈ c.opens), I.map (c.germ hq) = s q

lemma Idl.patch (I : Idl X) : Patch I.st := fun p => by
  obtain ⟨c,h⟩ := X.exists_affChart p
  exact ⟨c,h,_,fun _ => I.germ c⟩

variable {s : ∀ p : X.scheme.left, Ideal (X.stalk p)}
variable [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom]
  {I J : Idl X} {p : X.scheme.left}

lemma Patch.nhds (h : Patch s) (e : s p ≤ I.st p) :
    ∀ᶠ q in 𝓝 p, s q ≤ I.st q := by
  obtain ⟨c,m,J,r⟩ := h p
  have := chart_noeth c
  rw [← r p m,← I.germ _ m] at e
  filter_upwards [germ_le_nhds _ (IsNoetherian.noetherian _) e]
  rintro q ⟨g,k⟩
  rwa [← r q g, ← I.germ _ g]

lemma Idl.nhds (e : I.st p ≤ J.st p) : ∀ᶠ q in 𝓝 p, I.st q ≤ J.st q :=
  I.patch.nhds e

lemma Patch.clear [QuasiCompact X.scheme.hom] (h : Patch s) (I J : Idl X)
    (le : ∀ p ∉ J.V, I.st p ≤ s p) :
    ∃ n : ℕ, ∀ p, (J.st p)^n * I.st p ≤ s p := by
  refine uniform _ (fun p => ?_) ?_
  · obtain ⟨c,m,K,r⟩ := h p
    have := chart_noeth c
    have sub : J.val c.pt ≤ (col K (I.val c.pt)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf (fun P hP => ?_)
      let t : PrimeSpectrum c.S := ⟨P,hP.2⟩
      let q := X.probe c.pt t
      have g : q ∈ c.opens := (c.mem_opens q).mpr ⟨t,rfl⟩
      have k := le q
      rw [J.not_mem, ← J.germ _ g,germ_top,← I.germ _ g,← r q g,
        germ_le _ _ _ _ (IsNoetherian.noetherian _),c.prime_eq g t rfl] at k
      exact by_contra fun n => k n hP.1
    obtain ⟨n,e⟩ := Ideal.exists_pow_le_of_le_radical_of_fg sub (IsNoetherian.noetherian _)
    refine ⟨n,?_⟩
    filter_upwards [c.opens.isOpen.mem_nhds m] with q g
    rw [← J.germ _ g, ← I.germ _ g, ← r q g, ← Ideal.map_pow, ← Ideal.map_mul]
    exact Ideal.map_mono (le_col.mp e)
  · exact fun i j => ⟨max i j,fun p => Or.rec
      (le_trans (Ideal.mul_mono (Ideal.pow_le_pow_right (le_max_left _ _)) le_rfl))
      (le_trans (Ideal.mul_mono (Ideal.pow_le_pow_right (le_max_right _ _)) le_rfl))⟩

lemma stalk_noeth (p : X.scheme.left) : IsNoetherianRing (X.stalk p) := by
  obtain ⟨c,h⟩ := X.exists_affChart p
  have := chart_noeth c
  let := (c.germ h).toAlgebra
  have := c.stalk_isLocalization h
  exact IsLocalization.isNoetherianRing (c.prime h).asIdeal.primeCompl _ ‹_›

lemma Idl.finite [QuasiCompact X.scheme.hom] {ι : Type*}
    (f : ι → Idl X) (h : I ≤ ⨆ i, f i) :
    ∃ t : Finset ι, I ≤ ⨆ i ∈ t, f i := by
  classical
  refine uniform (fun t p => I.st p ≤ (⨆ i ∈ t, f i).st p) (fun p => ?_) ?_
  · have := stalk_noeth p
    obtain ⟨t,e⟩ := IsCompactElement.exists_finset_of_le_iSup
      ((Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (I.st p)))
      _ ((h p).trans_eq (st_iSup _ _))
    exact ⟨t,Idl.nhds (by simpa)⟩
  · exact fun i j => ⟨i ∪ j,fun p => Or.rec
      (fun e => e.trans (iSup_le_iSup_of_subset (f:=f) Finset.subset_union_left p))
      (fun e => e.trans (iSup_le_iSup_of_subset (f:=f) Finset.subset_union_right p))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

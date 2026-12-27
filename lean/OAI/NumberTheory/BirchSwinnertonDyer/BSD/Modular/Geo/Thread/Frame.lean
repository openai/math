module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Deck

/-!
# Marked Tate-normal families on the modular curve stage
-/

@[expose] public noncomputable section

/-!
## Tate-normal markings over the full function field
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.Geo.Thread

open Common GF Ell Cubic UpperHalfPlane WeierstrassCurve

variable {c : TCard}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M : Type} [AddCommGroup M]

/-- A marking with prescribed affine coordinates (the slot for zero ignored). -/
def Weft (b : c.B →+* R) (x y : M → R) : Prop :=
  ∃ p : M →+ c.E.pt b, ∀ i, i ≠ 0 → ∃ h,
    p i = aff (c.W c.T) b (x i) (y i) h

namespace Weft

variable {b : c.B →+* R} {x y : M → R} (w : Weft b x y)

def p (w : Weft b x y) : M →+ c.E.pt b := w.choose

theorem slot {i} (hi : i ≠ 0) : ∃ h, w.p i = aff (c.W c.T) b (x i) (y i) h :=
  w.choose_spec i hi

variable (f : R →+* S) {d : c.B →+* S}

theorem slot_map (h : f.comp b = d) {i} (hi : i ≠ 0) :
    ∃ e, c.E.map f h (w.p i) = aff (c.W c.T) d (f (x i)) (f (y i)) e := by
  obtain ⟨e,r⟩ := w.slot hi
  rw [r]
  exact ⟨_,map_aff ..⟩

include w in
theorem map (h : f.comp b = d) : Weft d (f ∘ x) (f ∘ y) :=
  ⟨(c.E.map f h).comp w.p, fun _ hi => w.slot_map f h hi⟩

theorem descend {ι : Type} (f : ι → R →+* S)
    (inj : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (h : ∀ i, Weft ((f i).comp b) (f i ∘ x) (f i ∘ y)) :
    Weft b x y := by
  classical
  have t := c.abDim.proper
  have : c.E.Separated := ⟨c.E.space.model, by
    change AlgebraicGeometry.IsSeparated c.E.scheme.hom
    infer_instance⟩
  have eq (m : M) (hm : m ≠ 0) :
      ((c.W c.T).map b).toAffine.Equation (x m) (y m) := by
    rw [Affine.equation_iff]
    refine inj _ _ fun i => ?_
    obtain ⟨e,-⟩ := (h i).slot hm
    simp only [map_add,map_mul,map_pow]
    exact (Affine.equation_iff ..).mp e
  let p (m : M) : c.E.pt b := if hm : m ≠ 0 then aff _ _ _ _ (eq m hm) else 0
  have p0 : p 0 = 0 := by simp [p]
  have e (m i) : c.E.map (f i) rfl (p m) = (h i).p m := by
    by_cases hm : m = 0
    · simp [hm,p0]
    obtain ⟨r,hr⟩ := (h i).slot hm
    unfold p
    rw [hr,_root_.dite_eq_left (show m ≠ 0 from hm)]
    exact map_aff ..
  refine ⟨⟨⟨p,p0⟩, fun m n => ?_⟩, fun i hi => ⟨_,_root_.dite_eq_left hi⟩⟩
  refine c.E.maps_ext f (b:=fun i => (f i).comp b) (fun _ => rfl) inj fun i => ?_
  rw [map_add,e,e,e,map_add]

theorem move {x' y' : M → S} (w' : Weft d x' y') (h : f.comp b = d)
    {i k : M} (e : i = 0 ↔ k = 0)
    (hx : f (x i) = x' k) (hy : f (y i) = y' k) :
    c.E.map f h (w.p i) = w'.p k := by
  by_cases hi : i = 0
  · rw [e.mp hi,hi,map_zero,map_zero,map_zero]
  obtain ⟨_,m⟩ := w.slot_map f h hi
  obtain ⟨_,m'⟩ := w'.slot (mt e.mpr hi)
  rw [m,m']
  exact (aff_eq_aff _).mpr ⟨hx,hy⟩

end Weft

variable {t : Mark c.r} (ht : 4 ≤ addOrderOf t)

include ht in
theorem card_normal (τ : ℍ) :
    change ht τ • short τ = c.W ((cardT t).mer τ) := by
  have sm : c.r • t = 0 := by ext; simp [nsmul_eq_mul]
  rw [normalized, TCard.W,TCard.c]
  split
  · rename_i h
    rw [norm_four ht (h ▸ sm),sub_zero]
  · rename_i h
    rw [norm_five ht ((c.ok.resolve_left h) ▸ sm)]

private lemma hol_ext (x y : F.holRing) (e : ∀ τ, F.eval τ x = F.eval τ y) : x = y :=
  Subtype.ext <| F.ext (Mer.ext e)

private lemma hol_unit (x : F.holRing) (h : ∀ τ, F.eval τ x ≠ 0) :
    IsUnit x := by
  have n : x.val ≠ 0 := fun e => h default ((congrArg _ (Subtype.ext e)).trans (map_zero _))
  have u : x.val⁻¹ ∈ F.holRing := by
    rw [F.mem_holRing,F.Hol,map_inv₀]
    exact Mer.hol_inv h
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,u⟩,Subtype.ext (mul_inv_cancel₀ n)⟩

private theorem card_good :
    IsUnit (c.δ (⟨cardT t,cardT_hol ht⟩ : F.holRing)) := by
  refine hol_unit _ fun τ => ?_
  rw [c.map_δ, F.eval_apply,← isUnit_iff_ne_zero,← c.isElliptic_W]
  change (c.W ((cardT t).mer τ)).IsElliptic
  rw [← card_normal ht]
  infer_instance

include ht in
theorem card_good_F : IsUnit (c.δ (cardT t)) := by
  have h := (card_good ht).map F.holRing.val
  rw [c.map_δ] at h
  exact h

private lemma j_relation (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    W.Δ * W.j = W.c₄ ^ 3 := by
  rw [j, ← mul_assoc]
  have hn : W.Δ ≠ 0 := ((isElliptic_iff W).mp inferInstance).ne_zero
  simp [hn]

include ht in
theorem card_j :
    c.δ (cardT t) * F.j = c.c₄ (cardT t) ^ 3 := by
  let x : F.holRing := ⟨_,cardT_hol ht⟩
  have r : c.δ x * ⟨_,F.hol_j⟩ = c.c₄ x ^ 3 := by
    apply hol_ext
    intro τ
    rw [map_mul,c.map_δ,map_pow,c.map_c₄,F.eval_apply,F.eval_apply]
    change c.δ ((cardT t).mer τ) * F.j.mer τ = _
    rw [← j_eq, ← variableChange_j _ (change ht τ),← c.Δ_W,← c.c₄_W, ← card_normal ht]
    exact j_relation _
  have hr := congrArg F.holRing.val r
  rw [map_mul,c.map_δ,map_pow,c.map_c₄] at hr
  exact hr

variable {N : ℕ} [NeZero N]

include ht in
private theorem card_weft_C (τ : ℍ) (b : c.B →+* ℂ) (hb : b c.T = (cardT t).mer τ) :
    Weft b (fun i : Mark N => (cardX t i).mer τ) (fun i => (cardY t i).mer τ) := by
  let v := change ht τ
  have he : v⁻¹ • (c.W c.T).map b = short τ := by
    rw [c.map_W,hb,← card_normal ht,inv_smul_smul]
  let f := (Change.hom _ he).app (.id ℂ)
  refine ⟨f.comp ((ofPt (short τ) (.id ℂ)).toAddMonoidHom.comp (mark τ N)), ?_⟩
  intro i hi
  change ∃ _, f (ofPt _ _ (mark τ N i)) = aff _ _ _ _ _
  have ex : (cardX t i).mer τ = Change.xNew v⁻¹ (X i τ) := by
    rw [(cardX_spec i ht τ).eq]
    simp [Change.xNew,VariableChange.inv_def,v,change]
    ring
  have ey : (cardY t i).mer τ = Change.yNew v⁻¹ (X i τ) (Y i τ) := by
    rw [(cardY_spec i ht τ).eq]
    simp [Change.yNew,VariableChange.inv_def,v,change]
    ring
  dsimp only
  erw [mark_eq hi,ofPt_some,ex,ey]
  exact ⟨_, Change.hom_aff ..⟩

include ht in
theorem card_weft (b : c.B →+* F) (hb : b c.T = cardT t) :
    Weft b (cardX t (N:=N)) (cardY t) := by
  let d := c.lift _ (card_good ht)
  let x (i : Mark N) : F.holRing := ⟨_,cardX_hol i ht⟩
  let y (i : Mark N) : F.holRing := ⟨_,cardY_hol i ht⟩
  have w : Weft d x y := by
    refine Weft.descend (fun τ => (F.eval τ).toRingHom) hol_ext fun τ => ?_
    exact card_weft_C ht τ _ (by unfold d; rw [RingHom.comp_apply,c.lift_T]; rfl)
  exact w.map F.holRing.val.toRingHom (c.B_ext _ _ (by unfold d; rw [hb,RingHom.comp_apply,c.lift_T]; rfl))

private lemma regular : ∃ τ, (short τ).c₄ ≠ 0 ∧ (short τ).c₆ ≠ 0 := by
  obtain ⟨τ,h⟩ : ∃ τ, e4 τ * e6 τ ≠ 0 := by
    by_contra! hn
    apply mul_ne_zero e4_ne e6_ne
    refine Mer.ext fun τ => ?_
    rw [(Mer.Spec.zero (z:=τ)).eq]
    exact (((hol_e4 τ).spec.mul (hol_e6 τ).spec).eq.trans (hn τ))
  refine ⟨τ,by rw [c4]; exact left_ne_zero_of_mul h,?_⟩
  rw [c₆_of_isShortNF,a6,(B_spec τ).eq]
  have := right_ne_zero_of_mul h
  simp [this]

include ht in
theorem card_fiber {u : Mark c.r} (hu : 4 ≤ addOrderOf u) (e : cardT t = cardT u) :
    t = u ∨ t = -u := by
  obtain ⟨τ,h₄,h₆⟩ := regular
  let a := change ht τ
  let b := change hu τ
  have m : a • short τ = b • short τ := by rw [card_normal,card_normal,e]
  have f := congrArg c₄ m
  have g := congrArg c₆ m
  have h := congrArg b₂ m
  rw [variableChange_c₄,variableChange_c₄,mul_left_inj' h₄] at f
  rw [variableChange_c₆,variableChange_c₆,mul_left_inj' h₆,
    show 6=2+4 from rfl,pow_add,pow_add,f,mul_left_inj' (by simp)] at g
  rw [variableChange_b₂,variableChange_b₂,g,mul_right_inj' (by simp),add_right_inj,
      mul_right_inj' (by norm_num)] at h
  exact (X_fiber (by rintro rfl; simp at ht) (by rintro rfl; simp at hu) τ).mp h

end BSD.Modular.Geo.Thread

/-!
## Tate-normal markings on tuple algebras
-/

namespace BSD.Modular.Geo.Thread

open Common Auto GF Ell

variable {U : Level}
variable {c : TCard}
variable {N : ℕ} [NeZero N]

open scoped MatrixGroups

/-- Tag-adjusted mark. -/
def back (k : Khat) : Mark N ≃+ Mark N :=
  Mark.acting (Khat.reduce N k)⁻¹

lemma back_mul (kl : Khat) (k : Khat) (i : Mark N) :
    back (kl*k) i = back kl (back k i) := by
  simp [back,Mark.acting,Mark.act_mul]

lemma back_one (i : Mark N) : back 1 i = i := by simp [back,Mark.acting]

lemma back_id {k : Khat} (h : Khat.reduce N k = 1) (i : Mark N) :
    back k i = i := by simp [back,h,Mark.acting]

lemma back_int (γ : SL(2,ℤ)) (i : Mark N) :
    back (Khat.int γ) i = i.act (GF.red N γ⁻¹) := by
  simp [back,Mark.acting,E.red_int]

lemma back_fix (h : U ≤ Level.principal N) (i : Mark N) {k : Khat} (hk : k ∈ U.compact) :
    back k i = i :=
  back_id ((Level.mem_principal _).mp (Level.compact_mono h hk)) i

lemma back_spin (σ : ℂ ≃+* ℂ) (k : Khat) (i : Mark N) :
    Mark.act (back (D σ * k) i) (dmat N σ) = back k i := by
  simp [back,Mark.acting,←Mark.act_mul]

/-- A level at which the Tate-normal parameter descends. -/
structure Tuft (c : TCard) (U : Level) where
  t : Mark c.r
  order : 4 ≤ addOrderOf t
  deep : U ≤ Level.principal c.r

namespace Tuft

variable (a : Tuft c U)

def T : E U := E.extend U (fun k => cardT (back k a.t)) (by
  constructor
  · intro γ k
    dsimp only; rw [← map_inv,cardT_slash,back_mul,back_int]
  · intro k v hv
    dsimp only; rw [back_mul,back_fix a.deep _ hv])

lemma eval_T (k : Khat) :
    E.eval (includeG k) a.T = cardT (back k a.t) :=
  E.eval_extend ..

lemma order_back (k : Khat) : 4 ≤ addOrderOf (back k a.t) := by
  rw [(back k).addOrderOf_eq a.t]
  exact a.order

lemma good : IsUnit (c.δ a.T) := by
  refine E.isUnit_iff.mpr fun k => ?_
  rw [c.map_δ,eval_T]
  exact (card_good_F (a.order_back k)).ne_zero

lemma relation : c.δ a.T * E.j U = c.c₄ a.T ^ 3 := by
  refine E.ext fun k => ?_
  rw [map_mul,map_pow,c.map_δ,c.map_c₄,E.eval_j,eval_T]
  exact card_j (a.order_back k)

lemma pull {V : Level} (b : Tuft c V) (h : V ≤ U) (ht : b.t = a.t) :
    E.pull h a.T = b.T :=
  E.ext (fun k => by rw [E.eval_pull,eval_T,eval_T,ht])

def b : c.B →+* E U := c.lift _ a.good

lemma b_T : a.b c.T = a.T := c.lift_T ..

lemma gal_T (σ : ℂ ≃+* ℂ) : E.gal U σ a.T = a.T :=
  E.ext fun k => by rw [E.eval_gal_int,eval_T,cardT_gal,back_spin,eval_T]

lemma deck_T {l : Khat} (h) (ht : back l a.t = a.t) :
    E.deck (includeG l) h a.T = a.T :=
  E.ext fun k => by rw [E.eval_deck_int,eval_T,back_mul,ht,eval_T]

variable (hn : U ≤ Level.principal N)

def X (hn : U ≤ Level.principal N) (i : Mark N) : E U :=
  E.extend U (fun k => cardX (back k a.t) (back k i)) (by
    constructor
    · intro γ k
      dsimp only; rw [← map_inv,cardX_slash,back_mul,back_int,back_mul,back_int]
    · intro k v hv
      dsimp only; rw [back_mul,back_fix a.deep _ hv,back_mul,back_fix hn _ hv])

lemma eval_X (i) (k : Khat) :
    E.eval (includeG k) (a.X hn i) = cardX (back k a.t) (back k i) :=
  E.eval_extend ..

lemma gal_X (σ : ℂ ≃+* ℂ) (i) : E.gal U σ (a.X hn i) = a.X hn i :=
  E.ext fun k => by rw [E.eval_gal_int,eval_X,cardX_gal,back_spin,back_spin,eval_X]

lemma deck_X {l : Khat} (h) (ht : back l a.t = a.t) (i) :
    E.deck (includeG l) h (a.X hn i) = a.X hn (back l i) :=
  E.ext fun k => by rw [E.eval_deck_int,eval_X,back_mul,ht,back_mul,eval_X]

def Y (hn : U ≤ Level.principal N) (i : Mark N) : E U :=
  E.extend U (fun k => cardY (back k a.t) (back k i)) (by
    constructor
    · intro γ k
      dsimp only; rw [← map_inv,cardY_slash,back_mul,back_int,back_mul,back_int]
    · intro k v hv
      dsimp only; rw [back_mul,back_fix a.deep _ hv,back_mul,back_fix hn _ hv])

lemma eval_Y (i) (k : Khat) :
    E.eval (includeG k) (a.Y hn i) = cardY (back k a.t) (back k i) :=
  E.eval_extend ..

lemma gal_Y (σ : ℂ ≃+* ℂ) (i) : E.gal U σ (a.Y hn i) = a.Y hn i :=
  E.ext fun k => by rw [E.eval_gal_int,eval_Y,cardY_gal,back_spin,back_spin,eval_Y]

lemma deck_Y {l : Khat} (h) (ht : back l a.t = a.t) (i) :
    E.deck (includeG l) h (a.Y hn i) = a.Y hn (back l i) :=
  E.ext fun k => by rw [E.eval_deck_int,eval_Y,back_mul,ht,back_mul,eval_Y]

lemma weft : Weft a.b (a.X hn) (a.Y hn) := by
  refine Weft.descend (fun k => (E.eval (includeG k)).toRingHom)
    (fun _ _ e => E.ext e) fun k => ?_
  have w := card_weft (N:=N) (a.order_back k) ((E.eval (includeG k)).toRingHom.comp a.b)
    (by rw [RingHom.comp_apply,b_T]; exact eval_T ..)
  refine ⟨w.p.comp (back k).toAddMonoidHom, fun i hi => ?_⟩
  simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,eval_X,eval_Y]
  exact w.slot (by simpa)

def mark : Mark N →+ c.E.pt a.b := (a.weft hn).p

lemma inj {K : Type} [Field K] (f : E U →+* K)
    {d : c.B →+* K} (h : f.comp a.b = d) :
    Function.Injective ((c.E.map f h).comp (a.mark hn)) := by
  rw [injective_iff_map_eq_zero]
  intro i hi
  by_contra nz
  obtain ⟨_,e⟩ := (a.weft hn).slot_map f h nz
  exact Cubic.aff_ne_zero _ _ _ _ (e.symm.trans hi)

lemma gal_mark (σ : ℂ ≃+* ℂ) (f : E U →+* E U)
    (hf : ∀ x, f x = E.gal U σ x)
    (h : f.comp a.b = a.b) (i) :
    c.E.map f h (a.mark hn i) = a.mark hn i :=
  (a.weft hn).move f (a.weft hn) h Iff.rfl
    (by rw [hf,gal_X]) (by rw [hf,gal_Y])

lemma deck_mark {l : Khat} (hl) (ht : back l a.t = a.t)
    (f : E U →+* E U)
    (hf : ∀ x, f x = E.deck (includeG l) hl x)
    (h : f.comp a.b = a.b) (i) :
    c.E.map f h (a.mark hn i) = a.mark hn (back l i) :=
  (a.weft hn).move f (a.weft hn) h (by simp)
    (by rw [hf,deck_X _ _ _ ht]) (by rw [hf,deck_Y _ _ _ ht])

private lemma back_minus (k : Khat) (i : Mark N) :
    back (Khat.int (-1) * k) i = -back k i := by
  rw [back_mul,back_int,inv_neg_one]
  ext j
  fin_cases j <;> simp [Mark.act_apply]

private lemma eval_minus (k : Khat) (x : E U) :
    E.eval (includeG (Khat.int (-1) * k)) x = E.eval (includeG k) x := by
  have m : GQ.int (-1) = GQ.scalar (-1) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  rw [E.eval_int,m,← map_inv,F.slash_scalar]

variable {K : Type} [Field K] {d : c.B →+* K} {f g : E U →+* K}

/-- Embeddings agreeing on `T` and constants are represented by a
common evaluation of the full modular field, varying only the tag.
Moreover we can align the two tags at the normalizing mark. -/
lemma align [IsAlgClosed K] (e : f a.T = g a.T)
    (hc : ∀ x, f (algebraMap ℂ _ x) = g (algebraMap ℂ _ x)) :
    ∃ (σ : F →+* K) (k l : Khat), back k a.t = back l a.t ∧
      (∀ x, f x = σ (E.eval (includeG k) x)) ∧
      (∀ x, g x = σ (E.eval (includeG l) x)) := by
  have ej : f (E.j U) = g (E.j U) := by
    apply (a.good.map f).mul_right_inj.mp
    rw [← map_mul,a.relation,map_pow,c.map_c₄,c.map_δ,e,
      ←c.map_c₄,←c.map_δ,← map_mul,a.relation,map_pow]

  let : Algebra ℂ K := (f.comp (algebraMap ℂ (E U))).toAlgebra
  let f' : E U →ₐ[ℂ] K := ⟨f, fun _ => rfl⟩
  let g' : E U →ₐ[ℂ] K := ⟨g, fun x => (hc x).symm⟩
  obtain ⟨σ,k,hk⟩ := E.exists_tag f'
  obtain ⟨l,hl⟩ := E.tag_conjugate g' σ (by
    rw [← E.eval_j (U:=U) k, ← hk]; exact ej.symm)
  have r : cardT (back k a.t) = cardT (back l a.t) := by
    apply σ.injective
    rw [← eval_T, ← eval_T]; exact (hk _).symm.trans (e.trans (hl _))
  rcases card_fiber (a.order_back _) (a.order_back _) r with m|m
  · exact ⟨σ,k,l,m,hk,hl⟩
  · exact ⟨σ,k,Khat.int (-1) * l,by rw [back_minus,m],hk,
      fun x => by rw [eval_minus]; exact hl x⟩

lemma align_reduce {σ : F →+* K} {k l : Khat}
    (e : back k a.t = back l a.t)
    (hk : ∀ x, f x = σ (E.eval (includeG k) x)) (hl : ∀ x, g x = σ (E.eval (includeG l) x))
    (hf : f.comp a.b = d) (hg : g.comp a.b = d)
    (m : ∀ i, c.E.map f hf (a.mark hn i) = c.E.map g hg (a.mark hn i)) :
    Khat.reduce N k = Khat.reduce N l := by
  have all (i : Mark N) : back k i = back l i := by
    obtain ⟨j,hj⟩ := (back l).surjective (back k i)
    suffices i = j by rw [← hj, this]
    apply a.inj hn g hg
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← m]
    by_cases ni : i = 0
    · subst i
      simp at hj
      simp [hj]
    have nj : j ≠ 0 := by rintro rfl; exact ni (by simpa using hj.symm)
    obtain ⟨_,ht⟩ := (a.weft hn).slot_map f hf ni
    obtain ⟨_,hr⟩ := (a.weft hn).slot_map g hg nj
    rw [mark,ht,hr]
    apply (Cubic.aff_eq_aff _).mpr
    rw [hk,hk,hl,hl, eval_X,eval_Y,eval_X,eval_Y,hj,e]
    exact ⟨rfl,rfl⟩
  apply inv_injective
  ext i j
  have h := congrFun (all ((1 : GL2 (ZMod N)) i)) j
  simpa [back, Mark.acting,Mark.row_act] using h

end Tuft
end BSD.Modular.Geo.Thread

/-!
## The marked elliptic family on a stage
-/

namespace BSD.Modular.Geo.Thread

open Common Auto GF

variable {q : Nat.Primes} (s : Stage q)

local notation "c" => TCard.atPrime q

def start (n : ℕ) : Mark n := fun _ => 1

lemma start_order (n : ℕ) [NeZero n] : addOrderOf (start n) = n := by
  have h (m : ℕ) : addOrderOf (start n) ∣ m ↔ n ∣ m := by
    simp [addOrderOf_dvd_iff_nsmul_eq_zero,funext_iff,start,nsmul_eq_mul,
      ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_antisymm ((h n).mpr dvd_rfl) ((h _).mp dvd_rfl)

lemma r_dvd : (c).r ∣ s.N := by
  unfold TCard.atPrime
  split
  · exact s.five ‹_›
  · exact s.four ‹_›

def tuft {U : Level} (h : U ≤ s.G) : Tuft c U where
  t := start (c).r
  order := by
    rw [start_order]
    rcases (c).ok with h|h <;> omega
  deep := h.trans (Level.principal_le s.pos.ne' (r_dvd s))

def coord : E s.G := (tuft s le_rfl).T

lemma pull_coord {U : Level} (h : U ≤ s.G) :
    E.pull h (coord s) = (tuft s h).T :=
  (tuft s le_rfl).pull _ _ rfl

abbrev full := tuft s s.FG

local notation "A" => full s

lemma wild : s.F ≤ Level.principal q.val :=
  Level.principal_le (mul_ne_zero s.pos.ne' q.prop.ne_zero) (dvd_mul_left ..)

def slots {n : ℕ} [NeZero n] (h : s.F ≤ Level.principal n) :
    Mark n →+ ((c).E.tors n).pt (A).b where
  toFun i := ⟨(A).mark h i, by
    change n • (A).mark h i = 0
    rw [← map_nsmul, show n • i = 0 by ext; simp [nsmul_eq_mul],map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma approx (x : E s.F) {k l : Khat}
    (h : Khat.reduce s.N k = Khat.reduce s.N l)
    (h' : Khat.reduce q.val k = Khat.reduce q.val l) :
    E.eval (includeG k) x = E.eval (includeG l) x := by
  refine E.eval_same_int _ ?_
  have hg : k⁻¹ * l ∈ s.G.compact := by
    apply (Level.mem_principal _).mpr
    rw [map_mul,map_inv,h,inv_mul_cancel]
  rw [Level.mem_compact]
  intro p
  rcases eq_or_ne p q with rfl|hn
  · rw [Stage.F_self, LocalLevel.mem_ball_one,← Khat.reduce_prime, map_mul,map_inv,h',inv_mul_cancel]
  · rw [s.F_ne hn]
    exact Level.mem_compact.mp hg p

def tower : Bad.Tower q (c).E (c).T (E s.F) where
  dim := (c).abDim
  single := (c).B_ext
  b := (A).b
  n := s.N
  pos := s.pos
  away := s.cop
  labels := Mark s.N
  tame := slots s s.FG
  marking := slots s (wild s)
  injective f h := fun _ _ e => (A).inj (wild s) f h (congrArg Subtype.val e)
  separates f g hf hg hc tame marking := by
    have e : f (A).T = g (A).T := by
      rw [← (A).b_T]
      exact DFunLike.congr_fun (hf.trans hg.symm) _
    obtain ⟨σ,k,l,eq,hk,hl⟩ := (A).align e hc
    have hr := (A).align_reduce s.FG eq hk hl hf hg
      (fun i => congrArg Subtype.val (tame i))
    have hq := (A).align_reduce (wild s) eq hk hl hf hg
      (fun i => congrArg Subtype.val (marking i))
    exact RingHom.ext fun x => by rw [hk,hl,approx s x hr hq]

lemma coord_tower : (tower s).coord = E.pull s.FG (coord s) := by
  rw [pull_coord]
  exact (A).b_T

private lemma compat (f : E s.F →+* E s.F) (h : f (A).T = (A).T) :
    f.comp (tower s).b = (tower s).b := by
  change f.comp (A).b = (A).b
  apply (c).B_ext
  rw [RingHom.comp_apply,(A).b_T,h]

lemma tower_gal (σ : ℂ ≃+* ℂ) :
    (tower s).Operator (E.gal s.F σ).toRingHom 1 where
  compat := compat s _ ((A).gal_T σ)
  fix_tame i := Subtype.ext ((A).gal_mark s.FG σ _ (fun _=>rfl) (compat s _ ((A).gal_T σ)) i)
  move r := by
    rw [Bad.back_one]
    exact Subtype.ext ((A).gal_mark (wild s) σ _ (fun _=>rfl) (compat s _ ((A).gal_T σ)) r)

private lemma tower_stab (k : Khat) (hk : k ∈ s.G.compact) :
    (tower s).Operator
      (E.deck (includeG k) (s.normalF k)).toAlgHom.toRingHom (Khat.reduce q.val k) := by
  have t : back k (A).t = (A).t := back_fix (tuft s le_rfl).deep _ hk
  have r := compat s (E.deck (includeG k) (s.normalF k)).toAlgHom.toRingHom
    ((A).deck_T (s.normalF k) t)
  refine ⟨r,fun i => Subtype.ext ?_,fun j => Subtype.ext ?_⟩
  · have d := (A).deck_mark s.FG (s.normalF k) t _ (fun _=>rfl) r i
    rw [back_fix (le_refl s.G) _ hk] at d
    exact d
  exact (A).deck_mark (wild s) (s.normalF k) t _ (fun _=>rfl) r j

lemma tower_deck (h : Bad.HQ q) :
    (tower s).Operator (s.deckF h).toAlgHom.toRingHom h := by
  let k := hereHat q (liftK q h)
  have hk : k ∈ s.G.compact := by simp [k]
  have hr := tower_stab s k hk
  have x : reduceK q (k q) = h := by simp [k]
  rw [← s.deckF_stabilizer k hk, Khat.reduce_prime,x] at hr
  exact hr

private lemma mult_unit : IsUnit (TCard.mult q : ZMod s.N) := by
  have h : IsUnit (q.val : ZMod s.N) :=
    (ZMod.isUnit_iff_coprime ..).mpr (q.prop.coprime_iff_not_dvd.mpr s.cop)
  rcases TCard.mult_eq q with e|e <;> rw [e] <;> push_cast
  exacts [h.pow _,(h.pow _).neg]

private lemma back_z {m : ℕ} [NeZero m] (i : Mark m) (z : Uhat)
    (h : (((Uhat.reduce m z)⁻¹).val : ZMod m) = TCard.mult q) :
    back (Khat.scalar z) i = TCard.mult q • i := by
  rw [back,Khat.reduce_scalar,← map_inv]
  ext k
  fin_cases k <;> simp [-map_inv, Mark.acting, Mark.act_apply, zsmul_eq_mul,h,mul_comm]

lemma tower_scale : ∃ z : Uhat, (tower s).Scaling
    (E.deck (includeG (Khat.scalar z)) (s.normalF _)).toAlgHom.toRingHom (TCard.mult q) := by
  obtain ⟨u,hu⟩ := mult_unit s
  obtain ⟨z,hz⟩ := Uhat.reduce_surjective s.N (u⁻¹)
  have t : back (Khat.scalar z) (A).t = (A).t := by
    have e : Uhat.reduce (c).r z = 1 := by
      rw [← Uhat.cast_reduce (r_dvd s), hz,map_inv,inv_eq_one]
      apply Units.ext
      change ZMod.castHom (r_dvd s) _ u.val = 1
      rw [hu,map_intCast]
      have h : ((TCard.mult q - 1 : ℤ) : ZMod (c).r) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (TCard.dvd_mult_sub q)
      simpa [sub_eq_zero] using h
    exact back_id (by rw [Khat.reduce_scalar,e,map_one]) _
  have r := compat s (E.deck _ (s.normalF (Khat.scalar z))).toAlgHom.toRingHom
    ((A).deck_T _ t)
  refine ⟨z,r, fun i => Subtype.ext ?_⟩
  have d := (A).deck_mark s.FG (s.normalF _) t _ (fun _=>rfl) r i
  rw [back_z (q:=q) _ _ (by rw [hz,inv_inv,hu]),map_zsmul] at d
  exact d

end BSD.Modular.Geo.Thread

end OAI.NumberTheory.BirchSwinnertonDyer

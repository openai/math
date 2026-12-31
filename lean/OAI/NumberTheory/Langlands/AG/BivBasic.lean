module

public import OAI.NumberTheory.Langlands.AG.BivCore

/-!
# Bivariant operations: basic API and change of base
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

section

variable {C : Type*} [Category* C] {X Y Z T U V : C}
  {f : Y ⟶ X} {g : Z ⟶ Y} {u : T ⟶ X} {v : U ⟶ Y} {w : V ⟶ Z}
  {p : U ⟶ T} {r : V ⟶ T}

/-- For `obtain ⟨U, v, p, s⟩ := obtain_pb f u`. -/
lemma obtain_pb [HasPullbacks C] (f : Y ⟶ X) (u : T ⟶ X) :
    ∃ (U : C) (v : U ⟶ Y) (p : U ⟶ T), IsPullback v p f u :=
  ⟨_, _, _, IsPullback.of_hasPullback f u⟩

/-- For splitting vertically an arbitrary pullback of `g ≫ f`. -/
lemma split_pb (s : IsPullback w r (g ≫ f) u) (t : IsPullback v p f u) :
    ∃ q, IsPullback w q g v ∧ q ≫ p = r :=
  ⟨_, s.of_bot' t, t.lift_snd _ _ _⟩

/-- For pullbacks in two stages (horizontally). -/
lemma map_pb {u' : V ⟶ X} {v' : Z ⟶ Y} {p' : Z ⟶ V}
    (s : IsPullback v p f u) (s' : IsPullback v' p' f u')
    {a : T ⟶ V} (eu : a ≫ u' = u) :
    ∃ b, IsPullback b p p' a ∧ b ≫ v' = v := by
  subst u
  exact ⟨_, s.of_right' s', s'.lift_fst _ _ _⟩

end

variable {C : Type 1} [Category.{1} C] [BM C] {X Y Z T U : C}
  {f : Y ⟶ X} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

lemma BRep.base (hf : BRep f) (s : IsPullback v p f u) : BRep p := by
  intro _ _ _ _ _ _ t
  exact hf (t.paste_horiz s)

lemma BRep.source [Good X] (hf : BRep f) : Good Y := hf (.id_horiz f)

lemma BRep.comp [HasPullbacks C] {g : Z ⟶ Y} (hg : BRep g) (hf : BRep f) :
    BRep (g ≫ f) := by
  intro T V _ u w r s
  obtain ⟨U, v, p, t⟩ := obtain_pb f u
  obtain ⟨q, h, -⟩ := split_pb s t
  have := hf t
  exact hg h

section

variable [BMLaws C]

export BMLaws (push_id push_comp push_grade)

lemma BRep.of_good [Good X] [Good Y] (f : Y ⟶ X) : BRep f := BMLaws.rep_good f

lemma BProper.rep (hf : BProper f) : BRep f := BMLaws.proper_rep hf

lemma BProper.iso (f : Y ⟶ X) [IsIso f] : BProper f := BMLaws.proper_iso f

lemma BRep.iso (f : Y ⟶ X) [IsIso f] : BRep f := (BProper.iso f).rep

lemma BProper.id (X : C) : BProper (𝟙 X) := .iso _

lemma BRep.id (X : C) : BRep (𝟙 X) := .iso _

lemma BProper.base (hf : BProper f) (s : IsPullback v p f u) : BProper p :=
  BMLaws.proper_base hf s

lemma BProper.comp {g : Z ⟶ Y} (hg : BProper g) (hf : BProper f) :
    BProper (g ≫ f) := BMLaws.proper_comp hg hf

lemma push_push_eq [Good X] [Good Y] [Good Z] {g : Z ⟶ Y} {r : Z ⟶ X}
    (hg : BProper g) (hf : BProper f) (w : g ≫ f = r) (z : CH Z) :
    push f (push g z) = push r z :=
  w ▸ (push_comp hg hf z).symm

lemma push_inv [Good X] [Good Y] (f : Y ⟶ X) [IsIso f] (x : CH Y) :
    push (inv f) (push f x) = x := by
  rw [push_push_eq (.iso _) (.iso _) (IsIso.hom_inv_id f), push_id]

lemma inv_push [Good X] [Good Y] (f : Y ⟶ X) [IsIso f] (x : CH X) :
    push f (push (inv f) x) = x := by
  rw [push_push_eq (.iso _) (.iso _) (IsIso.inv_hom_id f), push_id]

lemma push_bijective [Good X] [Good Y] (f : Y ⟶ X) [IsIso f] :
    Function.Bijective (push f) :=
  ⟨Function.LeftInverse.injective (push_inv f), fun x => ⟨_, inv_push f x⟩⟩

instance [HasPullbacks C] [Good X] [Good Y] [Good T] (f : Y ⟶ X) (u : T ⟶ X) :
    Good (pullback f u) :=
  BRep.of_good f (.of_hasPullback f u)

end

namespace Raw

/-- A relation specifying an operation, square by square. -/
def Rule (f : Y ⟶ X) : Type 1 :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄,
    IsPullback v p f u → (CH T →ₗ[ℚ] CH U) → Prop

/-- Construct a natural operation by giving a rule with existence
and naturality (which also takes care of independence of choices). -/
lemma Rule.exists_natural [BMLaws C] (P : Rule f) (hf : BRep f)
    (hex : ∀ (T U : C) [Good T] (u : T ⟶ X) (v : U ⟶ Y) (p : U ⟶ T)
      (s : IsPullback v p f u), ∃ m, P s m)
    (hn : ∀ ⦃T U T' U' : C⦄ [Good T] [Good T']
      ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
      ⦃u' : T' ⟶ X⦄ ⦃v' : U' ⟶ Y⦄ ⦃p' : U' ⟶ T'⦄
      ⦃s : IsPullback v p f u⦄ ⦃s' : IsPullback v' p' f u'⦄
      ⦃a : T ⟶ T'⦄ ⦃b : U ⟶ U'⦄,
      BProper a → a ≫ u' = u → b ≫ v' = v → b ≫ p' = p ≫ a →
      ∀ ⦃m m'⦄, P s m → P s' m' →
        ∀ x, m' (push a x) = push b (m x)) :
    ∃ α : Raw f, α.Natural ∧
      ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
        ⦃s : IsPullback v p f u⦄ ⦃m⦄, P s m → α.act s = m := by
  let α : Raw f := fun s => (@hex _ _ s.good _ _ _ s.pb).choose
  have h : ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
      (s : IsPullback v p f u), P s (α.act s) :=
    fun _ _ _ _ _ _ s => (hex _ _ _ _ _ s).choose_spec
  refine ⟨α, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ s s' _ _ ha eu ev ep
    exact hn ha eu ev ep (h s) (h s')
  · intro T U _ u v p s m hm
    have := hf s
    exact LinearMap.ext fun x => by
      simpa only [push_id] using
        hn (.id _) (Category.id_comp u) (Category.id_comp v) (by simp) hm (h s) x

/-- Base change along a cartesian square. -/
def base (α : Raw f) (s : IsPullback v p f u) : Raw p :=
  fun t => letI := t.good; α.act (t.pb.paste_horiz s)

lemma base_act {S R : C} [Good S] {a : S ⟶ T} {b : R ⟶ U} {q : R ⟶ S}
    (α : Raw f) (s : IsPullback v p f u) (t : IsPullback b q p a) :
    (α.base s).act t = α.act (t.paste_horiz s) := rfl

lemma Natural.base {α : Raw f} (h : α.Natural) (s : IsPullback v p f u) :
    (α.base s).Natural := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ t t' a b ha eu ev ep
  rw [base_act, base_act]
  exact h _ _ ha (by rw [← Category.assoc, eu]) (by rw [← Category.assoc, ev]) ep

lemma Commutes.base {L : C} {g : L ⟶ Z} {α : Raw f} {β : Raw g}
    (h : α.Commutes β) (s : IsPullback v p f u) : (α.base s).Commutes β := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t l w x
  rw [base_act, base_act]
  simpa only [Category.assoc] using h (t.paste_horiz s) l w x

lemma Valid.base [Biv C] {α : Raw f} (h : α.Valid) (s : IsPullback v p f u) :
    (α.base s).Valid :=
  ⟨h.natural.base s, fun _ _ _ _ r n c => (h.central r n c).base s⟩

end Raw

namespace Op

variable [Biv C]

section

variable [Good T]

lemma mk_act (α : Raw f) (h : α.Valid) (s : IsPullback v p f u) :
    (mk α h).act s = α.act s := by rw [act, raw_mk]

@[simp] lemma zero_act (s : IsPullback v p f u) : (0 : Op f).act s = 0 := by
  unfold act raw; rw [map_zero]; rfl

@[simp] lemma add_act (α β : Op f) (s : IsPullback v p f u) :
    (α + β).act s = α.act s + β.act s := by
  unfold act raw; rw [map_add]; rfl

@[simp] lemma neg_act (α : Op f) (s : IsPullback v p f u) :
    (-α).act s = -α.act s := by
  unfold act raw; rw [map_neg]; rfl

@[simp] lemma sub_act (α β : Op f) (s : IsPullback v p f u) :
    (α - β).act s = α.act s - β.act s := by
  unfold act raw; rw [map_sub]; rfl

@[simp] lemma smul_act (r : ℚ) (α : Op f) (s : IsPullback v p f u) :
    (r • α).act s = r • α.act s := by
  unfold act raw; rw [map_smul]; rfl

/-- Action as a linear map. -/
def actₗ (s : IsPullback v p f u) : Op f →ₗ[ℚ] CH T →ₗ[ℚ] CH U where
  toFun α := α.act s
  map_add' _ _ := add_act _ _ _
  map_smul' _ _ := smul_act _ _ _

@[simp] lemma actₗ_apply (s : IsPullback v p f u) (α : Op f) :
    actₗ s α = α.act s := rfl

end

/-- Action on the base itself. -/
def eval [Good X] (α : Op f) : CH X →ₗ[ℚ] CH Y := α.act (.id_horiz f)

lemma HasDegree.eval [Good X] {α : Op f} {i : ℤ} (h : α.HasDegree i)
    {j : ℤ} {x : CH X} (hx : x ∈ grade X j) :
    α.eval x ∈ grade Y (j - i) := h _ hx

/-- Base change along a cartesian square. -/
def base (α : Op f) (s : IsPullback v p f u) : Op p :=
  mk _ (α.valid.base s)

lemma base_act {S R : C} [Good S] {a : S ⟶ T} {b : R ⟶ U} {q : R ⟶ S}
    (α : Op f) (s : IsPullback v p f u) (t : IsPullback b q p a) :
    (α.base s).act t = α.act (t.paste_horiz s) := by
  rw [base, mk_act]; rfl

lemma HasDegree.base {α : Op f} {i : ℤ} (h : α.HasDegree i)
    (s : IsPullback v p f u) : (α.base s).HasDegree i := by
  intro _ _ _ _ _ _ t _ _ hx
  rw [base_act]
  exact h _ hx

/-- Base change as a linear map. -/
def baseₗ (s : IsPullback v p f u) : Op f →ₗ[ℚ] Op p where
  toFun α := α.base s
  map_add' _ _ := by apply ext; intros; simp only [base_act, add_act]
  map_smul' _ _ := by apply ext; intros; simp only [base_act, smul_act, RingHom.id_apply]

@[simp] lemma baseₗ_apply (s : IsPullback v p f u) (α : Op f) :
    baseₗ s α = α.base s := rfl

@[simp] lemma base_id (α : Op f) : α.base (.id_horiz f) = α := by
  apply ext
  intros
  simp only [base_act, Category.comp_id]

lemma base_base {S R : C} {a : S ⟶ T} {b : R ⟶ U} {q : R ⟶ S}
    (α : Op f) (s : IsPullback v p f u) (t : IsPullback b q p a) :
    (α.base s).base t = α.base (t.paste_horiz s) := by
  apply ext
  intros
  simp only [base_act, Category.assoc]

lemma base_eval [Good T] (α : Op f) (s : IsPullback v p f u) :
    (α.base s).eval = α.act s := by
  simp only [eval, base_act, Category.id_comp]

lemma act_transport [Good T] (α : Op f) {v' : Z ⟶ Y} {p' : Z ⟶ T}
    (s : IsPullback v p f u) (s' : IsPullback v' p' f u)
    {b : U ⟶ Z} (ev : b ≫ v' = v) (ep : b ≫ p' = p) (x : CH T) :
    α.act s' x = push b (α.act s x) := by
  simpa only [push_id] using
    α.natural s s' (.id _) (Category.id_comp _) ev (by rw [Category.comp_id]; exact ep) x

/-- Extensionality using any preferred choice of pullback square. -/
lemma ext_of_exists {α β : Op f}
    (h : ∀ (T : C) [Good T] (u : T ⟶ X),
      ∃ (U : C) (v : U ⟶ Y) (p : U ⟶ T) (s : IsPullback v p f u),
        ∀ x, α.act s x = β.act s x) :
    α = β := by
  apply ext
  intro T U _ u v p s x
  obtain ⟨Z, v', p', t, e⟩ := h T u
  obtain ⟨b, ev, ep⟩ := s.exists_lift v' p' t.w
  rw [α.act_transport t s ev ep, β.act_transport t s ev ep, e]

/-- Transport along an equality of arrows. -/
def cast {g : Y ⟶ X} (α : Op f) (h : f = g) : Op g := h ▸ α

@[simp] lemma cast_rfl (α : Op f) : α.cast rfl = α := rfl

lemma cast_act [Good T] {g : Y ⟶ X} (α : Op f) (h : f = g)
    (s : IsPullback v p g u) :
    (α.cast h).act s = α.act (h.symm ▸ s) := by
  subst g; rfl

lemma HasDegree.cast {α : Op f} {i : ℤ} (h : α.HasDegree i)
    {g : Y ⟶ X} (e : f = g) : (α.cast e).HasDegree i := by
  subst g; exact h

/-- Homogeneous part of given degree. -/
def graded (f : Y ⟶ X) (i : ℤ) : Submodule ℚ (Op f) where
  carrier := {α | α.HasDegree i}
  zero_mem' := by
    intro _ _ _ _ _ _ _ _ _ _
    rw [zero_act]
    exact Submodule.zero_mem _
  add_mem' {α β} ha hb := by
    change α.HasDegree i at ha
    change β.HasDegree i at hb
    intro _ _ _ _ _ _ s _ _ hx
    rw [add_act]
    exact Submodule.add_mem _ (ha s hx) (hb s hx)
  smul_mem' r α ha := by
    change α.HasDegree i at ha
    intro _ _ _ _ _ _ s _ _ hx
    rw [smul_act]
    exact Submodule.smul_mem _ r (ha s hx)

lemma mem_graded {α : Op f} {i : ℤ} : α ∈ graded f i ↔ α.HasDegree i := Iff.rfl

end Op
end OAI.NumberTheory.Langlands.AG

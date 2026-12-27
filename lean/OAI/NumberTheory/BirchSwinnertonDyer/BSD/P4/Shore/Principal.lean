module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections

/-! # Finite principal parts and support -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open Wide Shore P2 Limits

namespace Shore

variable {R : Realization} (X : Shore R) (q : ℝ)
variable {a b : Caps}

lemma below_iff : Below a b ↔ Covers sky b a :=
  ⟨Below.covers, fun h p => h (finite_closed p)⟩

lemma embed_ext {D} {f g : X.Γ q a ⟶ D}
    (h : ∀ {c} hc (s : Below c a), X.embed q a hc s ≫ f = X.embed q a hc s ≫ g) :
    f = g :=
  (X.sea q).embed_ext sky a arch_mem (fun hc t => h hc (below_iff.mpr t))

@[reassoc]
lemma embed_raise (h : Below a b) {c} (hc : (X.X q).High c) (t : Below c a) :
    X.embed q a hc t ≫ X.raise le_rfl h =
      X.embed q b hc (t.trans h) := by
  rw [← cancel_mono (X.β q b),Category.assoc,raise_β,embed_β,embed_β]

@[reassoc]
lemma inc_embed (h : Below a b) {c} (hc : (X.X q).High c) (e : c ≤ a) :
    (heart R).map ((X.X q).inc hc e) ≫ X.embed q b (hc.mono e) h =
      X.embed q b hc ((Below.of_le e).trans h) :=
  (X.sea q).inc_embed sky b arch_mem hc e h.covers

@[reassoc]
lemma residue_tr (a : Caps) (p : Nat.Primes) {k : ℝ} (l : ℝ)
    (hk : k ≤ -a (.finite p)) {k' l'} (u : k' ≤ k) (v : l' ≤ l) :
    X.residue q a p l hk ≫ (heart R).map ((X.floorBand q p).tr u v) =
      X.residue q a p l' (u.trans hk) :=
  (X.sea q).read_tr sky a arch_mem (finite_closed _) l hk u v

@[reassoc]
lemma raise_residue (h : Below a b) (p : Nat.Primes) {k} (l : ℝ)
    (hk : k ≤ -b (.finite p)) :
    X.raise le_rfl h ≫ X.residue q b p l hk =
      X.residue q a p l (hk.trans (neg_le_neg (h p))) := by
  apply embed_ext
  intro c hc u
  rw [embed_raise_assoc,embed_residue,embed_residue]

lemma residue_zero (a : Caps) (p : Nat.Primes) {k : ℝ} (l : ℝ)
    (hk : k ≤ -a (.finite p)) (hl : l ≤ -a (.finite p)) :
    X.residue q a p l hk = 0 := by
  rw [← X.residue_tr q a p l le_rfl hk le_rfl]
  have z := (heart R).map_isZero ((X.floorBand q p).empty hl)
  rw [z.eq_of_tgt (X.residue q a p l le_rfl) 0,zero_comp]

def raiseRet (a b : Caps) : X.Γ q b ⟶ X.Γ q a :=
  (X.sea q).incl sky b arch_mem ≫ (X.sea q).ret sky a arch_mem

@[reassoc]
lemma raise_ret (h : Below a b) :
    X.raise le_rfl h ≫ X.raiseRet q a b = 𝟙 _ := by
  apply embed_ext
  intro c hc t
  rw [embed_raise_assoc,raiseRet,embed,(X.sea q).embed_incl_assoc,Category.comp_id]; rfl


private lemma criterion {C : Type*} [Category* C] [Preadditive C]
    {A B D : C} (i : A ⟶ B) (p : B ⟶ D) (r : B ⟶ A) (s : D ⟶ B)
    (hr : i ≫ r = 𝟙 _) (hs : s ≫ p = 𝟙 _) (hp : i ≫ p = 0)
    (h : ∀ (f : B ⟶ B), i ≫ f = 0 → s ≫ f = 0 → f = 0) :
    Splits i p := by
  refine ⟨⟨r, s - s ≫ r ≫ i, hp, hr, ?_, ?_⟩⟩
  · simp [Preadditive.sub_comp,hp,hs]
  rw [← sub_eq_zero]
  apply h
  · rw [Preadditive.comp_sub, Preadditive.comp_add,
      ← Category.assoc,hr,← Category.assoc i,hp]
    simp
  · rw [Preadditive.comp_sub,Preadditive.comp_add,← Category.assoc s p,hs]
    simp


/-- Set finite depth. -/
abbrev slot (a : Caps) (p : Nat.Primes) (k : ℝ) : Caps :=
  anchor a (.finite p) k

namespace slot

variable {p r : Nat.Primes} {k l : ℝ}

@[simp] lemma same : slot a p k (.finite p) = -k := anchor.same ..

lemma away (ne : r ≠ p) : slot a p k (.finite r) = a (.finite r) :=
  anchor.away (mt (Place.finite.inj) ne)

@[simp] lemma arch : slot a p k Shore.arch = a Shore.arch :=
  anchor.away (finite_ne_arch p).symm

lemma depth (a : Caps) (p) (k) : k = -slot a p k (.finite p) := anchor.depth ..

lemma mono (p) (e : Below a b) (d : k ≤ l) : Below (slot a p l) (slot b p k) := by
  intro r
  by_cases h : r = p
  · subst r; simpa
  rw [away h,away h]
  exact e r

lemma anti (d : k ≤ l) : Below (slot a p l) (slot a p k) :=
  mono p (.refl a) d

lemma le (e : Below a b) (d : k ≤ -a (.finite p)) : Below a (slot b p k) := by
  intro r
  by_cases h : r = p
  · subst r; rw [same]; exact le_neg.mpr d
  rw [away h]
  exact e r

lemma ge (e : Below a b) (d : -b (.finite p) ≤ k) : Below (slot a p k) b := by
  intro r
  by_cases h : r = p
  · subst r; rw [same]; exact neg_le.mpr d
  rw [away h]
  exact e r

end slot


lemma Below.to_le (h : Below a b) (k : a arch ≤ b arch) : a ≤ b := by
  intro v
  cases v with
  | finite p => exact h p
  | infinite u => cases u; exact k

/-- Set pole at infinity. -/
abbrev vent (a : Caps) (z : ℝ) : Caps := a.update arch z

namespace vent
variable {z : ℝ}

@[simp] lemma same : vent a z arch = z := update_self_apply ..

@[simp] lemma away (p : Nat.Primes) :
    vent a z (.finite p) = a (.finite p) :=
  update_of_ne _ _ (finite_ne_arch p)

lemma ge : Below a (vent a z) := fun _ => by simp

lemma le : Below (vent a z) a := fun _ => by simp

lemma high : ∃ z, (X.X q).High (vent a z) := by
  obtain ⟨b,h,d⟩ := (X.X q).raise a arch
  exact ⟨b arch, h.mono ((Below.trans
    (fun p => (d.away (finite_ne_arch p)).symm.le) ge).to_le (by simp))⟩
end vent

lemma embed_ext_vent (z₀ : ℝ) {D} {f g : X.Γ q a ⟶ D}
    (h : ∀ z ≥ z₀, ∀ hz : (X.X q).High (vent a z),
      X.embed q a hz vent.le ≫ f = X.embed q a hz vent.le ≫ g) :
    f = g := by
  apply embed_ext
  intro c hc e
  let z := max z₀ (c arch)
  have m : c ≤ vent a z := (e.trans vent.ge).to_le (by rw [vent.same]; exact le_max_right ..)
  rw [← X.inc_embed q vent.le hc m,Category.assoc,Category.assoc,h z (le_max_left ..)]


namespace vent
variable {p : Nat.Primes} {z z' : ℝ}

lemma mono (h : Below a b) (m : z ≤ z') : vent a z ≤ vent b z' :=
  (le.trans (h.trans ge)).to_le (by simpa)

lemma depth (a : Caps) (p) (k) (z) :
    k = -vent (slot a p k) z (.finite p) := by simp

lemma bump (a : Caps) (p) {k l : ℝ} (d : k ≤ l) :
    Bump (.finite p) (vent (slot a p l) z) (vent (slot a p k) z) := by
  refine ⟨mono (slot.anti d) le_rfl, ?_⟩
  intro v hv
  cases v with
  | finite r =>
    rw [away,away,slot.away (mt (congrArg _) hv),slot.away (mt (congrArg _) hv)]
  | infinite u => cases u; exact same.trans same.symm
end vent

theorem slot_splits (a : Caps) (p) {k l} (d : k ≤ l) :
    Splits (X.raise (le_refl q) (slot.anti d))
      (X.residue q (slot a p k) p l (slot.depth ..).le) := by
  obtain ⟨z₀,h₀⟩ := vent.high X q (a := slot a p l)
  let row {z} (h : (X.X q).High (vent (slot a p l) z)) :=
    (((X.sea q).frame.bump' h (vent.bump a p d) (vent.depth ..) (vent.depth ..)).map
      (heart R))
  let h₁ := h₀.mono (vent.bump a p d).le
  refine criterion _ _ _ ((row h₀).s ≫ X.embed q (slot a p k) h₁ vent.le)
    (X.raise_ret q _) ?_ ?_ ?_
  · rw [Category.assoc,embed_residue]
    exact (row h₀).s_p
  · rw [raise_residue,residue_zero _ _ _ _ _ _ (slot.depth ..).le]
  intro f hi hs
  apply X.embed_ext_vent q z₀
  intro z m h
  rw [comp_zero]
  let h' := h₀.mono (vent.mono (.refl _) m)
  obtain ⟨g,hg⟩ := (row h').ses.cokernel (X.embed q _ h vent.le ≫ f) (by
    rw [inc_embed_assoc, ← X.embed_raise_assoc q (slot.anti d) _ vent.le,hi,comp_zero])
  rw [← X.embed_residue q (slot a p k) h vent.le _ _ (slot.depth ..).le] at hg
  rw [← hg]
  have e := vent.mono (.refl (slot a p k)) m
  rw [← X.inc_embed q vent.le h₁ e, Category.assoc, Category.assoc, ← hg,
    ← Category.assoc ((heart R).map _) _ g, inc_embed_assoc,
    embed_residue, ← Category.assoc, (row h₀).s_p, Category.id_comp] at hs
  rw [hs,comp_zero]

end Shore
namespace Shore

/-- Pole profile supported on the allowed finite set. No condition at infinity. -/
def Support (S : Set Nat.Primes) (a : Caps) : Prop :=
  ∀ p : Nat.Primes, p ∉ S → a (.finite p) = 0

variable {S T : Set Nat.Primes} {a b : Caps}

namespace Support

lemma mono (h : Support S a) (k : S ⊆ T) : Support T a :=
  fun p e => h p (fun m => e (k m))

lemma zero : Support S 0 := fun _ _ => rfl

lemma univ : Support Set.univ a := fun _ h => False.elim (h trivial)

lemma sup (ha : Support S a) (hb : Support S b) : Support S (a ⊔ b) :=
  fun p h => by simp [ha p h,hb p h]

lemma add (ha : Support S a) (hb : Support S b) : Support S (a+b) :=
  fun p h => by simp [ha p h,hb p h]

lemma neg (ha : Support S a) : Support S (-a) :=
  fun p h => by simp [ha p h]

lemma slot (ha : Support S a) {p} (hp : p ∈ S) (k) : Support S (slot a p k) :=
  fun r h => (Shore.slot.away (ne_of_mem_of_not_mem hp h).symm).trans (ha r h)

lemma vent (ha : Support S a) (k) : Support S (vent a k) :=
  fun p h => by simp [ha p h]

lemma restrict (S : Set Nat.Primes) (a : Caps) :
    ∃ b, Support S b ∧ ∀ p ∈ S, b (.finite p) = a (.finite p) := by
  classical
  refine ⟨Finsupp.filter (fun v => ∃ p ∈ S, v = Place.finite p) a, ?_, ?_⟩ <;>
    intro p h <;> simp [h]

lemma high (ha : Support S a) {R : Realization} (X : Shore R) (q) :
    ∃ z, (X.X q).High z ∧ Below a z ∧ Support S z := by
  obtain ⟨r,w⟩ := Shore.vent.high X q (a := a)
  exact ⟨_,w,Shore.vent.ge,ha.vent _⟩

end Support

lemma Hom.In.pays {R : Realization} {X Y : Shore R} {f : X ⟶ Y}
    (h : f.In S) (q) (ha : Support S a) :
    ∃ r b, Support S b ∧ f.Pays q a r b := by
  obtain ⟨r,k⟩ := f.reaches q
  obtain ⟨c,t⟩ := f.spends a
  obtain ⟨b,hb,e⟩ := Support.restrict S c
  refine ⟨r,b,hb,k,fun p => ?_⟩
  by_cases hp : p ∈ S
  · rw [e p hp]; exact t p
  · rw [hb p hp,ha p hp,neg_zero]; exact h p hp

/-- Stage for sections. -/
structure Stage (S : Set Nat.Primes) where
  q : ℝ
  a : Caps
  support : Support S a

namespace Stage

instance : Preorder (Stage S) where
  le i j := i.q ≤ j.q ∧ Below i.a j.a
  le_refl _ := ⟨le_rfl,.refl _⟩

  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩

instance : Nonempty (Stage S) :=
  ⟨0,0,.zero⟩

instance : IsDirectedOrder (Stage S) :=
  ⟨fun i j =>
    ⟨⟨i.q ⊔ j.q, _,i.support.sup j.support⟩,
      ⟨le_sup_left,.of_le le_sup_left⟩,
      le_sup_right,.of_le le_sup_right⟩⟩

example : IsFiltered (Stage S) := inferInstance

end Stage

end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

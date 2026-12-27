module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Restrict

/-! # Meromorphic section maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open P2 Wide Log Depth

namespace Shore

variable {R : Realization} {X Y Z : Shore R} {q r t : ℝ}

/-- General pole bounds, physical. -/
abbrev Caps := Pole (Place ℚ)

/-- Open set for arithmetic sections. -/
abbrev sky : Finset (Place ℚ) := {arch}

theorem arch_mem : arch ∈ sky := Finset.mem_singleton_self _

theorem finite_closed (p : Nat.Primes) : Place.finite p ∉ sky :=
  Finset.mem_singleton.not.mpr (finite_ne_arch p)

abbrev archUp : sky := ⟨arch,arch_mem⟩

lemma eq_archUp (v : sky) : v = archUp :=
  Subtype.ext (Finset.mem_singleton.mp v.property)

variable {a b c : Caps}

/-- Finite bounds ≤ (ignores infinity) -/
def Below (a b : Caps) : Prop := ∀ p : Nat.Primes, a (.finite p) ≤ b (.finite p)

namespace Below

lemma of_le (h : a ≤ b) : Below a b := fun _ => h _

lemma refl (a : Caps) : Below a a := of_le le_rfl

lemma trans (h : Below a b) (k : Below b c) : Below a c := fun p => (h p).trans (k p)

lemma covers (h : Below a b) : Covers sky b a := by
  intro v hv
  cases v with
  | finite p => exact h p
  | infinite u => cases u; exact (hv arch_mem).elim

end Below

abbrev heart (R : Realization) : Raw R.A ⥤ L R := RCat.core R.W.tameA .L

section
variable (X) (q : ℝ) (a : Caps)

/-- Arithmetic sections. -/
abbrev Γ : L R := (X.sea q).Γ sky a arch_mem

def skyIso : (X.sea q).locals sky ≅ X.LA q arch where
  hom := RCat.σπ _ archUp
  inv := RCat.σι (fun v : sky => (X.sea q).LA v) archUp
  inv_hom_id := RCat.σι_σπ (fun v : sky => (X.sea q).LA v) archUp
  hom_inv_id := RCat.σπ_ext fun i => by
    rw [eq_archUp i, Category.assoc, RCat.σι_σπ]; simp

/-- Betti comparison on arithmetic sections. -/
def β : X.Γ q a ⟶ X.B :=
  (X.sea q).incl sky a arch_mem ≫ (X.skyIso q).hom ≫ X.beta q

instance : Mono (X.β q a) := by
  unfold β
  infer_instance

abbrev unfoldAt (v) : X.Γ q a ⟶ X.LA q v :=
  (X.sea q).exp sky a arch_mem v

@[reassoc] lemma β_eq :
    X.β q a = X.unfoldAt q a arch ≫ X.beta q := by
  unfold β
  exact (X.sea q).incl_σπ_assoc sky a arch_mem archUp (X.beta q)

abbrev embed (hb : (X.X q).High b) (h : Below b a) :
    (heart R).obj ((X.X q).E b) ⟶ X.Γ q a :=
  (X.sea q).embed sky a arch_mem hb h.covers

abbrev residue (p : Nat.Primes) {k : ℝ} (l : ℝ) (hk : k ≤ -a (.finite p)) :
    X.Γ q a ⟶ (heart R).obj ((X.floorBand q p).B k l) :=
  (X.sea q).read sky a arch_mem (finite_closed p) l hk

@[reassoc] lemma embed_unfoldAt (hb : (X.X q).High b) (h : Below b a) (v) :
    X.embed q a hb h ≫ X.unfoldAt q a v =
      (X.sea q).expand v hb :=
  (X.sea q).embed_exp ..

@[reassoc] lemma embed_β (hb : (X.X q).High b) (h : Below b a) :
    X.embed q a hb h ≫ X.β q a =
      (X.sea q).expand arch hb ≫ X.beta q := by
  rw [β_eq,embed_unfoldAt_assoc]

@[reassoc] lemma embed_residue (hb : (X.X q).High b) (h : Below b a)
    (p : Nat.Primes) {k : ℝ} (l : ℝ) (hk : k ≤ -a (.finite p)) :
    X.embed q a hb h ≫ X.residue q a p l hk =
      (heart R).map ((X.X q).read (.finite p) l hb (hk.trans (neg_le_neg (h p)))) :=
  (X.sea q).embed_read ..

end

namespace Hom

/-- Finite bounds permit the section map, target cutoff not yet specified. -/
def Spends (f : X ⟶ Y) (a b : Caps) : Prop :=
  ∀ p, f.Allows p (-a (.finite p)) (-b (.finite p))

/-- Finite and cutoff conditions for section map. -/
structure Pays (f : X ⟶ Y) (q : ℝ) (a : Caps) (r : ℝ) (b : Caps) : Prop where
  reaches : f.Reaches q r
  spends : f.Spends a b


variable {f f' : X ⟶ Y} {g : Y ⟶ Z} {m : X.sea q ⟶ Y.sea r}

lemma Rep.spends (h : f.Rep m) : f.Spends a b ↔ m.AllowsOff sky a b := by
  refine ⟨fun hf v hv _ => ?_,fun hm p => h.allows.mpr (hm (finite_closed p) _)⟩
  cases v with
  | finite p => exact h.allows.mp (hf p)
  | infinite u => cases u; exact (hv arch_mem).elim

lemma spends (f : X ⟶ Y) (a) : ∃ b, f.Spends a b := by
  obtain ⟨_,h⟩ := f.reaches 0
  obtain ⟨b,k⟩ := h.rep.exists_target (s:=sky) a
  exact ⟨_,h.spec.spends.mpr k⟩

namespace Spends

lemma mono (h : f.Spends a b) {a' b'} (x : Below a' a) (y : Below b b') :
    f.Spends a' b' :=
  fun p => (h p).mono (neg_le_neg (x p)) (neg_le_neg (y p))

lemma id (h : Below a b) : Spends (𝟙 X) a b :=
  fun p => .id (neg_le_neg (h p))

lemma comp (h : f.Spends a b) (k : g.Spends b c) : (f ≫ g).Spends a c :=
  fun p => (h p).comp (k p)

lemma zero : (0 : X ⟶ Y).Spends a b := fun _ => .zero

lemma add (h : f.Spends a b) (k : f'.Spends a b) : (f+f').Spends a b :=
  fun p => (h p).add (k p)

lemma neg (h : f.Spends a b) : (-f).Spends a b := fun p => (h p).neg


lemma sub (h : f.Spends a b) (k : f'.Spends a b) : (f-f').Spends a b :=
  fun p => (h p).sub (k p)

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)}
    (h : ∀ i ∈ s, (f i).Spends a b) : (∑ i ∈ s, f i).Spends a b :=
  fun p => .sum (fun i m => h i m p)

end Spends

namespace Pays

lemma mono (h : f.Pays q a r b) {q' r' a' b'}
    (e : q' ≤ q) (x : Below a' a) (d : r ≤ r') (y : Below b b') :
    f.Pays q' a' r' b' :=
  ⟨h.reaches.mono e d,h.spends.mono x y⟩

lemma post (h : f.Pays q a r b) (d : r ≤ t) (y : Below b c) :
    f.Pays q a t c :=
  h.mono le_rfl (.refl _) d y

lemma id (X : Shore R) (e : q ≤ r) (x : Below a b) :
    Pays (𝟙 X) q a r b :=
  ⟨.id X e,.id x⟩

lemma comp (h : f.Pays q a r b) (k : g.Pays r b t c) :
    (f ≫ g).Pays q a t c :=
  ⟨h.reaches.comp k.reaches,h.spends.comp k.spends⟩

lemma zero : (0 : X ⟶ Y).Pays q a r b := ⟨.zero,.zero⟩

lemma add (h : f.Pays q a r b) (k : f'.Pays q a r b) :
    (f+f').Pays q a r b :=
  ⟨h.reaches.add k.reaches,h.spends.add k.spends⟩


lemma neg (h : f.Pays q a r b) : (-f).Pays q a r b :=
  ⟨h.reaches.neg,h.spends.neg⟩

lemma sub (h : f.Pays q a r b) (k : f'.Pays q a r b) :
    (f-f').Pays q a r b :=
  ⟨h.reaches.sub k.reaches,h.spends.sub k.spends⟩

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)}
    (h : ∀ i ∈ s, (f i).Pays q a r b) :
    (∑ i ∈ s, f i).Pays q a r b :=
  Finset.sum_induction _ (Pays · q a r b) (fun _ _ => add) zero h

/-- Action on arithmetic sections. -/
def sectionMap (h : f.Pays q a r b) : X.Γ q a ⟶ Y.Γ r b :=
  h.reaches.rep.actΓ sky a b arch_mem

lemma sectionMap_eq (h : f.Pays q a r b) (e : f.Rep m) :
    h.sectionMap = m.actΓ sky a b arch_mem := by
  rw [sectionMap,h.reaches.eq e]

@[reassoc]
lemma sectionMap_unfoldAt (h : f.Pays q a r b) (e : f.Rep m) (v) :
    h.sectionMap ≫ Y.unfoldAt r b v =
      X.unfoldAt q a v ≫ m.localMap v := by
  rw [h.sectionMap_eq e]
  exact Atlantic.Hom.actΓ_exp arch_mem (e.spends.mp h.spends) v

@[reassoc]
lemma sectionMap_β (h : f.Pays q a r b) :
    h.sectionMap ≫ Y.β r b = X.β q a ≫ f.betti := by
  rw [β_eq,β_eq,h.sectionMap_unfoldAt_assoc h.reaches.spec,
    Category.assoc,h.reaches.beta]


@[reassoc] lemma sectionMap_residue (h : f.Pays q a r b) (e : f.Rep m)
    {p : Nat.Primes} {k l k' l' : ℝ}
    (hk : k ≤ -a (.finite p)) (hk' : k' ≤ -b (.finite p))
    (u : f.Allows p k k') (v : f.Allows p l l') :
    h.sectionMap ≫ Y.residue r b p l' hk' =
      X.residue q a p l hk ≫
        (heart R).map ((floorMap m p).app (u.atRep e) (v.atRep e)) := by
  rw [h.sectionMap_eq e]
  exact Atlantic.Hom.actΓ_read arch_mem (e.spends.mp h.spends)
    (finite_closed _) hk hk' (u.atRep e) (v.atRep e)

lemma ext (h : f.Pays q a r b) (d : X.Γ q a ⟶ Y.Γ r b)
    (e : d ≫ Y.β r b = X.β q a ≫ f.betti) :
    d = h.sectionMap :=
  (cancel_mono _).mp (e.trans h.sectionMap_β.symm)

@[reassoc] lemma sectionMap_comp (h : f.Pays q a r b) (k : g.Pays r b t c) :
    h.sectionMap ≫ k.sectionMap = (h.comp k).sectionMap := by
  apply ext
  rw [Category.assoc,sectionMap_β,sectionMap_β_assoc,comp_betti]

lemma congr_sectionMap (e : f = f') (h : f.Pays q a r b) (k : f'.Pays q a r b) :
    h.sectionMap = k.sectionMap := by subst e; rfl

lemma zero_sectionMap (h : (0 : X ⟶ Y).Pays q a r b) : h.sectionMap = 0 :=
  (h.ext _ (by simp)).symm


lemma add_sectionMap (h : f.Pays q a r b) (k : f'.Pays q a r b) :
    (h.add k).sectionMap = h.sectionMap + k.sectionMap := by
  symm; apply ext
  rw [Preadditive.add_comp,sectionMap_β,sectionMap_β,add_betti,Preadditive.comp_add]

lemma neg_sectionMap (h : f.Pays q a r b) :
    h.neg.sectionMap = -h.sectionMap := by
  symm; apply ext
  rw [Preadditive.neg_comp,sectionMap_β,neg_betti,Preadditive.comp_neg]

lemma sub_sectionMap (h : f.Pays q a r b) (k : f'.Pays q a r b) :
    (h.sub k).sectionMap = h.sectionMap - k.sectionMap := by
  symm; apply ext
  rw [Preadditive.sub_comp,sectionMap_β,sectionMap_β,sub_betti,Preadditive.comp_sub]

lemma sum_sectionMap {I : Type*} [Fintype I] {f : I → (X ⟶ Y)}
    (h : ∀ i, (f i).Pays q a r b)
    (k : (∑ i, f i).Pays q a r b) :
    k.sectionMap = ∑ i, (h i).sectionMap := by
  symm; apply ext
  rw [Preadditive.sum_comp,sum_betti,Preadditive.comp_sum]
  exact Finset.sum_congr rfl (fun _ _ => sectionMap_β _)


@[reassoc]
lemma embed_sectionMap (h : f.Pays q a r b)
    {s : X.X q ⟶ Y.X r} {l : Wet s} (e : f.Rep (smooth s l))
    {c d : Caps} (hc : (X.X q).High c) (hd : (Y.X r).High d)
    (u : Below c a) (v : Below d b) (w : s.Allows c d) :
    X.embed q a hc u ≫ h.sectionMap =
      (heart R).map (s.onE hc hd w) ≫ Y.embed r b hd v := by
  rw [h.sectionMap_eq e]
  exact Atlantic.embed_ofSmooth (X.sea q) (Y.sea r) s l arch_mem hc hd w u.covers v.covers

end Pays
end Hom

/-- Increase cutoff and finite caps. -/
def raise (X : Shore R) (h : q ≤ r) (k : Below a b) : X.Γ q a ⟶ X.Γ r b :=
  (Hom.Pays.id X h k).sectionMap

@[reassoc]
lemma raise_β (X : Shore R) (h : q ≤ r) (k : Below a b) :
    X.raise h k ≫ X.β r b = X.β q a := by
  rw [raise,Hom.Pays.sectionMap_β,id_betti,Category.comp_id]

lemma raise_eq (X : Shore R) (h : q ≤ r) (k : Below a b) :
    X.raise h k = (X.rise h).actΓ sky a b arch_mem :=
  (Hom.Pays.id X h k).sectionMap_eq (.rise X h)

@[simp] lemma raise_refl (X : Shore R) (q) (a) :
    X.raise (le_refl q) (.refl a) = 𝟙 _ := by
  rw [raise_eq,rise_refl,Atlantic.Hom.actΓ_id]


@[reassoc]
lemma raise_raise (X : Shore R) (h : q ≤ r) (k : Below a b)
    (h' : r ≤ t) (k' : Below b c) :
    X.raise h k ≫ X.raise h' k' = X.raise (h.trans h') (k.trans k') := by
  rw [← cancel_mono (X.β t c),Category.assoc,raise_β,raise_β,raise_β]

namespace Hom.Pays

variable {f : X ⟶ Y}

@[reassoc]
lemma sectionMap_raise (h : f.Pays q a r b)
    (d : r ≤ t) (y : Below b c) :
    h.sectionMap ≫ Y.raise d y = (h.post d y).sectionMap := by
  apply ext; rw [Category.assoc,raise_β,sectionMap_β]

@[reassoc]
lemma raise_sectionMap (h : f.Pays q a r b)
    (e : t ≤ q) (x : Below c a) :
    X.raise e x ≫ h.sectionMap = (h.mono e x le_rfl (.refl b)).sectionMap := by
  apply ext; rw [Category.assoc,sectionMap_β,raise_β_assoc]

@[reassoc]
lemma compare {q' r' a' b'}
    (h : f.Pays q a r b) (k : f.Pays q' a' r' b')
    (e : q ≤ q') (x : Below a a') (d : r ≤ r') (y : Below b b') :
    h.sectionMap ≫ Y.raise d y = X.raise e x ≫ k.sectionMap := by
  rw [sectionMap_raise,raise_sectionMap]

end Hom.Pays
end Shore

namespace Calm

open Shore
variable {R : Realization} {X Y : Calm R} {f : X ⟶ Y} {a b c : Caps}


lemma Fits.pays (h : Fits f c) (e : Below (a+c) b) (q) :
    f.carry.Pays q a q b := by
  refine ⟨f.reaches q, fun p => h.carry_allows ?_⟩
  rw [← neg_add']
  exact neg_le_neg (e p)

lemma Fits.pays_self (h : Fits f c) (e : Below c 0) (q) (a) :
    f.carry.Pays q a q a :=
  h.pays (fun p => add_le_of_nonpos_right (e p)) q

lemma Fits.pays_zero (h : Fits f 0) (q) (a) :
    f.carry.Pays q a q a :=
  h.pays_self (.refl _) q a

lemma sectionMap_eq {q} (h : f.carry.Pays q a q b) :
    h.sectionMap = (f.sea q).actΓ sky a b arch_mem :=
  h.sectionMap_eq (f.rep q)

end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

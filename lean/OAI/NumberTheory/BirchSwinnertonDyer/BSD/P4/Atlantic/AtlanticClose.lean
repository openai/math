module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AtlanticHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.ClosingY

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


/-! ## New heads and tails in a partial closing -/

variable (A)
section
variable (s t : Finset V) (k : V → ℤ)

abbrev headSlices (v : Closings s t) := (A.LA v).head (k v)
abbrev tailSlices (v : Closings s t) := (A.LA v).tail (k v)
abbrev heads : RCat T .L := RCat.sigma (A.headSlices s t k)
abbrev tails : RCat T .L := RCat.sigma (A.tailSlices s t k)

def headsOut : A.locals t ⟶ A.heads s t k :=
  RCat.σlift fun v => RCat.σπ _ v.place ≫ (A.LA v).proj _

def tailsIn : A.tails s t k ⟶ A.locals t :=
  RCat.σdesc fun v => (A.LA v).incl _ ≫ RCat.σι (fun w : t => A.LA w) v.place

variable {s t}

@[reassoc (attr := simp)] lemma headsOut_σπ (v : Closings s t) :
    A.headsOut s t k ≫ RCat.σπ _ v =
    RCat.σπ _ v.place ≫ (A.LA v).proj _ :=
  RCat.lift_σπ ..

@[reassoc (attr := simp)] lemma σι_tailsIn (v : Closings s t) :
    RCat.σι _ v ≫ A.tailsIn s t k =
    (A.LA v).incl _ ≫ RCat.σι (fun w : t => A.LA w) v.place :=
  RCat.σι_desc ..

end

variable {t : Finset V} {k : V → ℤ} (hs : o ∈ s)
    (e : Closing s t a b k)


/-! ## Γ close -/

def closeΓSES :
    Splitting (A.enlarge hs e.enlarge)
      (A.incl t b (e.sub hs) ≫ A.headsOut s t k) :=
  let M := A.model s a hs
  let N := A.model t b (e.sub hs)
  (M.closeΓSES N A.frame e).liftLiteral
    ((A.tame_model s a hs).closeΓSES (A.tame_model t b (e.sub hs))
      A.tame (fun _ => e)).both
    (M.closeΓSES_r_fringe N A.frame e).drop
    (M.closeΓSES_s_fringe N A.frame e).drop rfl rfl

/-- Criterion to be meromorphic after closing. -/
lemma exists_factor_enlarge {W : RCat T .L} (f : W ⟶ A.Γ t b (e.sub hs))
    (hf : ∀ v : Closings s t,
      f ≫ A.exp t b (e.sub hs) v ≫ (A.LA v).proj ((A.LA v).lt (k v)) = 0) :
    ∃ g, g ≫ A.enlarge hs e.enlarge = f := by
  refine ⟨f ≫ (A.closeΓSES hs e).r, ?_⟩
  rw [Category.assoc,(A.closeΓSES hs e).factor_i]
  apply RCat.σπ_ext
  intro v
  rw [Category.assoc,Category.assoc,A.headsOut_σπ,A.incl_σπ_assoc,Limits.zero_comp]
  exact hf v

/-! ## Y close -/

def closeY : A.Y t b (e.sub hs) ⟶ A.Y s a hs :=
  (((A.tame_model s a hs).closeY (A.tame_model t b (e.sub hs)) A.tame (fun _ => e)).isRMap ()
    ((A.model s a hs).closeY_fringe (A.model t b _) A.frame e).drop).toHom

lemma closeY_mat :
    (A.closeY hs e).mat =
      ((A.model s a hs).closeY (A.model t b (e.sub hs)) A.frame e).mat := rfl

def closeYSES :
    Splitting (A.tailsIn s t k ≫ A.proj t b (e.sub hs)) (A.closeY hs e) :=
  let M := A.model s a hs
  let N := A.model t b (e.sub hs)
  (M.closeYSES N A.frame e).liftLiteral
    ((A.tame_model s a hs).closeYSES (A.tame_model t b (e.sub hs))
      A.tame (fun _ => e)).both
    (M.closeYSES_r_fringe N A.frame e).drop
    (M.closeYSES_s_fringe N A.frame e).drop rfl rfl

lemma closeYSES_r_mat :
    (A.closeYSES hs e).r.mat =
      ((A.model s a hs).closeYSES (A.model t b (e.sub hs)) A.frame e).r.mat := rfl

lemma closeYSES_s_mat :
    (A.closeYSES hs e).s.mat =
      ((A.model s a hs).closeYSES (A.model t b (e.sub hs)) A.frame e).s.mat := rfl

lemma closeYSES_s :
    (A.closeYSES hs e).s =
    A.sec s a hs ≫ A.keep e.sub ≫ A.proj t b (e.sub hs) :=
  MatSystem.hom_ext (by rfl)

@[reassoc] lemma keep_closeY :
    A.keep e.sub ≫ A.proj t b (e.sub hs) ≫ A.closeY hs e = A.proj s a hs :=
  byLiteral ((A.model s a hs).keep_closeY (A.model t b (e.sub hs)) A.frame e)

@[reassoc] lemma proj_closeY (v : s) :
    RCat.σι (fun w : t => A.LA w) ⟨v,e.sub v.2⟩ ≫ A.proj t b (e.sub hs) ≫ A.closeY hs e =
    RCat.σι (fun w : s => A.LA w) v ≫ A.proj s a hs := by
  rw [← A.σι_keep e.sub v, Category.assoc,A.keep_closeY]

@[reassoc] lemma tailsIn_closeY :
    A.tailsIn s t k ≫ A.proj t b (e.sub hs) ≫ A.closeY hs e = 0 := by
  rw [← Category.assoc]
  exact (A.closeYSES hs e).zero

@[reassoc] lemma tail_closeY (v : Closings s t) :
    (A.LA v).incl ((A.LA v).ge (k v)) ≫
      RCat.σι (fun w : t => A.LA w) v.place ≫ A.proj t b (e.sub hs) ≫ A.closeY hs e = 0 := by
  rw [← A.σι_tailsIn_assoc k v,A.tailsIn_closeY,Limits.comp_zero]

instance : Epi (A.closeY hs e) :=
  (A.closeYSES hs e).ses.epi

def closeYSingle (v : Closings s t) (h : ∀ w, w = v) :
    Splitting
      ((A.LA v).incl ((A.LA v).ge (k v)) ≫
        RCat.σι (fun w : t => A.LA w) v.place ≫ A.proj t b (e.sub hs))
      (A.closeY hs e) :=
  (A.closeYSES hs e).changeSource (RCat.sigmaSingle (A.tailSlices s t k) v h).symm
    (by rw [← A.σι_tailsIn_assoc k v]; rfl)

lemma closeYSingle_s (v : Closings s t) (h : ∀ w, w = v) :
    (A.closeYSingle hs e v h).s = (A.closeYSES hs e).s := by rfl

/-- Old LA and new tails jointly span the Y for the larger open set. -/
lemma closeY_ext {W : RCat T .L} {f g : A.Y t b (e.sub hs) ⟶ W}
    (hold : ∀ v : s,
      RCat.σι (fun w : t => A.LA w) ⟨v,e.sub v.2⟩ ≫ A.proj t b (e.sub hs) ≫ f =
      RCat.σι (fun w : t => A.LA w) ⟨v,e.sub v.2⟩ ≫ A.proj t b (e.sub hs) ≫ g)
    (hnew : ∀ v : Closings s t,
      (A.LA v).incl ((A.LA v).ge (k v)) ≫
        RCat.σι (fun w : t => A.LA w) v.place ≫ A.proj t b (e.sub hs) ≫ f =
      (A.LA v).incl ((A.LA v).ge (k v)) ≫
        RCat.σι (fun w : t => A.LA w) v.place ≫ A.proj t b (e.sub hs) ≫ g) :
    f = g := by
  have i : A.keep e.sub ≫ A.proj t b (e.sub hs) ≫ f =
           A.keep e.sub ≫ A.proj t b (e.sub hs) ≫ g :=
    RCat.σι_ext (by simpa using hold)
  have j : A.tailsIn s t k ≫ A.proj t b (e.sub hs) ≫ f =
           A.tailsIn s t k ≫ A.proj t b (e.sub hs) ≫ g :=
    RCat.σι_ext (by simpa)
  rw [← (A.closeYSES hs e).out f, ← (A.closeYSES hs e).out g,A.closeYSES_s]
  simp only [Category.assoc,i,j]

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-! # Repeated products with shade at one place -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open Wide

/-- Composite of endomorphisms. -/
abbrev spoolEnd {C : Type*} [Category* C] {X : C} {n : ℕ} (f : Fin n → (X ⟶ X)) :=
  chain (X := fun _ => X) f

lemma spoolEnd_zero {C : Type*} [Category* C] {X : C} {n : ℕ} (f : Fin n → (X ⟶ X))
    (h : ¬ 0 < n) : spoolEnd f = 𝟙 _ := by
  obtain rfl : n = 0 := by omega
  exact chain_nil _

lemma good_spoolEnd {C : Type*} [Category* C] [Preadditive C] {T : TameSys C} [T.Law]
    {I : Type} {u : I → ℝ} {X : I → C} {n : I → ℕ} {f : ∀ i, Fin (n i) → (X i ⟶ X i)}
    (hx : T.GoodObj u X) (hn : Poly u (fun i => n i))
    (hf : T.GoodMap (fun p : Σ i, Fin (n i) => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => spoolEnd (f i)) := by
  refine .glue (fun i => 0 < n i) ?_ ?_
  · refine .chain_pos (X:=fun i : {i // 0 < n i} => fun _ => X i)
      (hn.comp Subtype.val) (fun i => i.property) ?_
    exact hf.reindex fun p : Σ i : {i // 0 < n i}, Fin (n i) => ⟨p.1,p.2⟩
  · exact (hx.id.reindex Subtype.val).congr fun i => (spoolEnd_zero _ i.property).symm
namespace Calm

variable {R : P2.Realization}
variable {X Y Z : Calm R} {v : Place ℚ}

/-- Strict at a place. -/
def Shade (v : Place ℚ) (f : X ⟶ Y) :=
  ∀ q, ((f.app q).localMap v).Fits 1

abbrev atBand (X : Calm R) (v : Place ℚ) (q k l : ℝ) :=
  ((X.X q).band v).B k l

lemma Fits.shade {f : X ⟶ Y} {a} (h : Fits f a) (hv : a v = 0) : Shade v f := by
  intro q
  have hh := h q v
  simpa [hv] using hh

namespace Shade

variable {f f' : X ⟶ Y} {g : Y ⟶ Z}

lemma id (v) (X : Calm R) : Shade v (𝟙 X) :=
  (Fits.id X).shade (by simp)

lemma zero : Shade v (0 : X ⟶ Y) :=
  (Fits.zero 0).shade (by simp)

lemma comp (h : Shade v f) (k : Shade v g) : Shade v (f ≫ g) := by
  intro q
  have a := (h q).comp (k q)
  rw [one_mul] at a
  exact a

lemma add (h : Shade v f) (k : Shade v f') : Shade v (f+f') := by
  intro q
  exact (h q).add (k q)

lemma neg (h : Shade v f) : Shade v (-f) := by
  intro q
  exact (h q).neg
lemma sub (h : Shade v f) (k : Shade v f') : Shade v (f-f') :=
  sub_eq_add_neg f f' ▸ h.add k.neg

abbrev map (h : Shade v f) (q k l : ℝ) : X.atBand v q k l ⟶ Y.atBand v q k l :=
  ((f.app q).localMap v).app ((h q).refl k) ((h q).refl l)

lemma map_congr (h : Shade v f) (h' : Shade v f') (e : f = f') (q k l) :
    h.map q k l = h'.map q k l := by subst e; rfl

lemma map_id (v) (X : Calm R) (q k l) :
    (id v X).map q k l = 𝟙 _ :=
  Band.Hom.app_id_self _ _ _

lemma map_zero (v) (X Y : Calm R) (q k l) :
    (zero : Shade v (0 : X ⟶ Y)).map q k l = 0 :=
  Band.Hom.app_zero _ _ _ _ _ _

lemma map_comp (h : Shade v f) (h' : Shade v g) (q k l) :
    (h.comp h').map q k l = h.map q k l ≫ h'.map q k l :=
  (Band.Hom.app_app ((h q).refl k) ((h q).refl l) ((h' q).refl k) ((h' q).refl l)).symm

lemma map_sub (h : Shade v f) (h' : Shade v f') (q k l) :
    (h.sub h').map q k l = h.map q k l - h'.map q k l :=
  Band.Hom.app_sub ((h q).refl k) ((h q).refl l) ((h' q).refl k) ((h' q).refl l)
lemma spool {n : ℕ} {g : Fin n → (X ⟶ X)} (h : ∀ i, Shade v (g i)) :
    Shade v (spoolEnd g) := by
  induction n with
  | zero =>
    rw [spoolEnd,chain_nil]
    exact id v X
  | succ n ih =>
    rw [spoolEnd,chain_cons]
    exact (h fstV).comp (ih fun i => h (tgt i))

lemma map_spool {n : ℕ} {g : Fin n → (X ⟶ X)} (h : ∀ i, Shade v (g i)) (q k l) :
    (spool h).map q k l = spoolEnd (fun i => (h i).map q k l) := by
  induction n with
  | zero =>
    rw [show _ = _ from map_congr (spool h) (id v X) (chain_nil _) q k l,
      map_id,spoolEnd,chain_nil]
  | succ n ih =>
    rw [map_congr _ ((h fstV).comp (spool fun i => h (tgt i))) (chain_cons _),
      map_comp _ (spool fun i => h (tgt i)),ih (fun i => h (tgt i))]
    symm
    exact chain_cons _

end Shade

namespace Good

variable {I : Type} {u : I → ℝ}

section
variable {X Y : I → Calm R} {f : ∀ i, X i ⟶ Y i} {a : I → Pole (Place ℚ)}

lemma shade_map (hf : Good u f a)
    (h : ∀ i, Shade v (f i)) {q k l} (mq : Poly u q) (mk : Moderate u k) (ml : Moderate u l) :
    R.W.tameA.GoodMap u (fun i => (h i).map (q i) (k i) (l i)) :=
  ((hf.steady.app mq).localMap (v:=fun _ => v) (.const ..)).here.app mk ml mk ml _ _

lemma of_shade (hx : Tame u X) (hy : Tame u Y) (ha : SmallPole Place.sizeR u a)
    (fits : ∀ i, Fits (f i) (a i))
    (h : ∀ i, Shade v (f i))
    (test : ∀ {K : Type} {w : K → ℝ} (r : K → I), Poly w (u ∘ r) →
      ∀ {q k l}, Poly w q → Moderate w k → Moderate w l →
      R.W.tameA.GoodMap w (fun i => (h (r i)).map (q i) (k i) (l i))) :
    Good u f a where
  source := hx
  target := hy
  small := ha
  flat := fits
  steady _ _ r e _ mq _ _ s d := by
    let m : Poly _ (u ∘ (r ∘ s)) := d.trans (e.comp s)
    let q := (mq.comp s).mono d
    let F := ((hx.reindex _).mono m).frame q
    let G := ((hy.reindex _).mono m).frame q
    refine MapTest.of_band F G ?_ (fun _ => fits _ _) v ?_
    · exact (Fee.Tame.shift ((ha.comp _).mono m)).here
    exact Band.MapTest.of_strict (F.band (.const ..)) (G.band (.const ..)) (fun _ => h _ _) (test _ m q)

end
lemma spool {X : I → Calm R} {n : I → ℕ} {g : ∀ i, Fin (n i) → (X i ⟶ X i)}
    {a : I → Pole (Place ℚ)} {b : (Σ i, Fin (n i)) → Pole (Place ℚ)}
    (hx : Tame u X) (hn : Poly u (fun i => n i))
    (hf : Good (fun p : Σ i, Fin (n i) => u p.1) (fun p => g p.1 p.2) b)
    (ha : SmallPole Place.sizeR u a) (fits : ∀ i, Fits (spoolEnd (g i)) (a i))
    (h : ∀ i j, Shade v (g i j)) :
    Good u (fun i => spoolEnd (g i)) a := by
  refine of_shade hx hx ha fits (fun i => Shade.spool (h i)) ?_
  intro K w r e q k l mq mk ml
  refine TameSys.GoodMap.congr ?_ (fun i => (Shade.map_spool (h (r i)) _ _ _).symm)
  refine good_spoolEnd ?_ ((hn.comp r).mono e) ?_
  · exact ((((hx.reindex r).mono e).frame mq).band (.const ..)).obj.here.B mk ml
  exact ((hf.reindex fun p : Σ i : K, Fin (n (r i)) => ⟨_,p.2⟩).mono
    (e.comp Sigma.fst)).shade_map (fun _ => h _ _) (mq.comp _) (mk.comp _) (ml.comp _)

lemma congr {X Y : I → Calm R} {f g : ∀ i, X i ⟶ Y i} {a b}
    (hf : Good u f a) (h : ∀ i, f i = g i) (k : ∀ i, a i = b i) :
    Good u g b := funext h ▸ funext k ▸ hf

end Good
end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

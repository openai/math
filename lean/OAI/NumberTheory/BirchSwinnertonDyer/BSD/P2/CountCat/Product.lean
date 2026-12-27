module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Internal

/-!
# Cartesian products as biproducts of counting labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Topology

namespace BSD.P2
open Count

namespace CountCat
variable {σ : Scale}

section
variable {X Y Z : CountCat σ} {u v : X ⟶ Y} {f g : ∀ n, X n → Y n}

theorem Rep.unique (hf : Rep u f) (hg : Rep v f) : u = v :=
  (hf.eq_iff hg).mpr (by rw [sub_self,cost_zero])

theorem Rep.of_eventually (hf : Rep u f) (h : ∀ᶠ n in σ.f, ∀ x, f n x = g n x) :
    Rep u g :=
  hf.congr ((cost_congr (x := f-g) (y := 0) (h.mono fun _ hn =>
    sub_eq_zero.mpr (funext hn))).trans (cost_zero σ))

theorem Rep.eq_of_eventually (hf : Rep u f) (hg : Rep v g)
    (h : ∀ᶠ n in σ.f, ∀ x, f n x = g n x) : u = v :=
  (hf.of_eventually h).unique hg

theorem comp_ofAdd (a : ∀ n, X n →+ Y n) (b : ∀ n, Y n →+ Z n) :
    ofAdd X Y a ≫ ofAdd Y Z b = ofAdd X Z (fun n => (b n).comp (a n)) :=
  ((rep_ofAdd a).comp (rep_ofAdd b)).unique (rep_ofAdd _)

theorem ofAdd_id :
    ofAdd X X (fun _ => AddMonoidHom.id _) = 𝟙 X :=
  (rep_ofAdd _).unique Rep.id

theorem ofAdd_add (a b : ∀ n, X n →+ Y n) :
    ofAdd X Y (a+b) = ofAdd X Y a + ofAdd X Y b :=
  (rep_ofAdd _).unique ((rep_ofAdd a).add (rep_ofAdd b))

theorem ofAdd_zero : ofAdd X Y 0 = 0 :=
  (rep_ofAdd _).unique Rep.zero

theorem Rep.nsmul (k : ℕ) (hf : Rep u f) : Rep (k • u) (k • f) := by
  induction k with
  | zero => rw [zero_smul, zero_smul]; exact Rep.zero
  | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact ih.add hf
end

variable (X Y : CountCat σ)

theorem thin_prod : Thin σ (fun n => X n × Y n) := by
  obtain ⟨I,m,hI,hm,he⟩ := X.thin
  obtain ⟨J,k,hJ,hk,hf⟩ := Y.thin
  let K : Index := ⟨fun n => I n ⊕ J n⟩
  let l (n) : K n → ℕ := Sum.elim (m n) (k n)
  refine ⟨K,l,?_,fun n => ?_,fun n => ?_⟩
  · have h := hI.add hJ
    rw [zero_add] at h
    refine h.congr fun n => ?_
    have hc : K.card n = I.card n + J.card n := Fintype.card_sum
    rw [hc,Nat.cast_add,add_div]
  · rintro (i|j)
    · exact hm n i
    · exact hk n j
  · let e : (∀ i, ZMod (l n i)) ≃+ (∀ i, ZMod (m n i)) × (∀ j, ZMod (k n j)) :=
      { toEquiv := Equiv.sumPiEquivProdPi (fun i : I n ⊕ J n => ZMod (l n i))
        map_add' := fun _ _ => rfl }
    exact ⟨((he n).some.prodCongr (hf n).some).trans e.symm⟩

theorem prod_rate :
    rate σ (fun n => Nat.card (X n × Y n)) = X.weight + Y.weight := by
  simp only [Nat.card_prod]
  exact rate_mul (Eventually.of_forall fun _ => Nat.card_pos)
    (Eventually.of_forall fun _ => Nat.card_pos)

protected def prod : CountCat σ where
  val n := X n × Y n
  thin := thin_prod ..
  bounded := by
    rw [prod_rate]
    exact ENNReal.add_ne_top.mpr ⟨X.bounded,Y.bounded⟩

theorem weight_prod : (X.prod Y).weight = X.weight + Y.weight := prod_rate ..

def prodFst : X.prod Y ⟶ X := ofAdd _ _ (fun _ => .fst _ _)
def prodSnd : X.prod Y ⟶ Y := ofAdd _ _ (fun _ => .snd _ _)
def prodInl : X ⟶ X.prod Y := ofAdd _ _ (fun _ => .inl _ _)
def prodInr : Y ⟶ X.prod Y := ofAdd _ _ (fun _ => .inr _ _)

lemma prodFst_rep : Rep (X.prodFst Y) (fun _ => Prod.fst) := rep_ofAdd _
lemma prodSnd_rep : Rep (X.prodSnd Y) (fun _ => Prod.snd) := rep_ofAdd _
lemma prodInl_rep : Rep (X.prodInl Y) (fun _ x => (x,0)) := rep_ofAdd _
lemma prodInr_rep : Rep (X.prodInr Y) (fun _ y => (0,y)) := rep_ofAdd _

def prodBicone : BinaryBicone X Y where
  pt := X.prod Y
  fst := X.prodFst Y
  snd := X.prodSnd Y
  inl := X.prodInl Y
  inr := X.prodInr Y
  inl_fst := ((prodInl_rep ..).comp (prodFst_rep ..)).unique Rep.id
  inl_snd := ((prodInl_rep ..).comp (prodSnd_rep ..)).unique Rep.zero
  inr_fst := ((prodInr_rep ..).comp (prodFst_rep ..)).unique Rep.zero
  inr_snd := ((prodInr_rep ..).comp (prodSnd_rep ..)).unique Rep.id

lemma prod_total : X.prodFst Y ≫ X.prodInl Y + X.prodSnd Y ≫ X.prodInr Y = 𝟙 _ :=
  (((prodFst_rep ..).comp (prodInl_rep ..)).add
    ((prodSnd_rep ..).comp (prodInr_rep ..))).eq_of_eventually Rep.id
      (Eventually.of_forall fun _ z =>
        Prod.ext (add_zero z.1) (zero_add z.2))

def prodBiconeIsBilimit : (prodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (prod_total ..)

end BSD.P2.CountCat

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Upgrade

/-!
# Diagram calculus

For compositional proofs that keep track of naturality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show

open CategoryTheory

variable {I : Type*} [Quiver I] {X Y Z W : Land} {p : Nat.Primes}
  {A B : Show I X}

def Good (p : Nat.Primes) (A : Show I X) : Prop :=
  ∀ i, Primary p (A.obj i)

def over (A : Show I X) (f : Y ⟶ X) : Show I Y :=
  A.thenDo (pull f) (fun t => pb f t)

def rt (A : Show I X) (f : X ⟶ Y) : Show I Y :=
  A.thenDo (R f) (fun t => rm f t)

theorem Sim.over (h : A ≈₀ B) (f : Y ⟶ X) : A.over f ≈₀ B.over f :=
  h.thenDo _ _ (fun _ d => d.pb _) (fun _ _ => inferInstance) (pb_comp f)

theorem Sim.rt (h : A ≈₀ B) (f : X ⟶ Y) : A.rt f ≈₀ B.rt f :=
  h.thenDo _ _ (fun _ d => d.rm _) (fun _ _ => inferInstance) (rm_comp f)

theorem Good.over (h : Good p A) (f : Y ⟶ X) : Good p (A.over f) :=
  fun i => (h i).pull _

theorem over_over (A : Show I X) (f : Y ⟶ X) (g : Z ⟶ Y) :
    (A.over f).over g ≈₀ A.over (g ≫ f) :=
  Sim.of_same fun _ => pb_pb _ _ _

theorem over_id (A : Show I X) : A.over (𝟙 X) ≈₀ A :=
  Sim.of_same fun _ => id_pb _

theorem via_rt {f : X ⟶ Y} {C : Show I Y}
    (e : ∀ i, pull f (C.obj i) ⟶ A.obj i)
    (he : ∀ i, Cart f (e i))
    (nat : ∀ {i j} (t : i ⟶ j), pb f (C.map t) ≫ e j = e i ≫ A.map t) :
    C ≈₀ A.rt f :=
  ⟨fun i => adj f (e i), fun i => (he i).deg.adj,
    fun i => (he i).isIso_adj, fun t => adj_square.mpr (nat t)⟩

theorem rt_id (A : Show I X) : A.rt (𝟙 X) ≈₀ A :=
  (via_rt (fun i => 𝟙 (A.obj i)) (fun _ => cart_iso (deg_id _)) (by
    intro i j t
    rw [id_pb]
    exact (Category.comp_id (A.map t)).trans (Category.id_comp _).symm)).symm

theorem rt_rt (A : Show I X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (A.rt f).rt g ≈₀ A.rt (f ≫ g) :=
  ⟨fun i => rcomp f g (A.obj i), fun _ => deg_rcomp ..,
    fun i => inferInstanceAs (IsIso (rcomp f g (A.obj i))), fun _ => rcomp_nat ..⟩

theorem rt_over {f : X ⟶ Y} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (hf : PBC p f) (sq : PB a b f g) (ha : Good p A) :
    (A.rt f).over g ≈₀ (A.over a).rt b :=
  ⟨fun i => bcMap sq.w (A.obj i), fun _ => deg_bcMap ..,
    fun i => (hf (ha i) sq).isIso, fun _ => bcMap_nat ..⟩

variable {f : X ⟶ Y} {g : Y ⟶ Z}

def lt (A : Show I X) (hf : Et f) : Show I Y :=
  A.thenDo (left hf) (fun t => lm hf t)

theorem Sim.lt (h : A ≈₀ B) (hf : Et f) : A.lt hf ≈₀ B.lt hf :=
  h.thenDo _ _ (fun _ d => d.lm _) (fun _ _ => inferInstance) (lm_comp hf)

theorem lt_lt (A : Show I X) (hf : Et f) (hg : Et g) :
    (A.lt hf).lt hg ≈₀ A.lt (hf.comp hg) :=
  Sim.symm ⟨fun i => lcomp hf hg (A.obj i), fun _ => deg_lcomp ..,
    fun i => inferInstanceAs (IsIso (lcomp hf hg (A.obj i))), fun _ => lcomp_nat ..⟩

theorem via_lt (hf : Et f) {C : Show I Y}
    (e : ∀ i, A.obj i ⟶ pull f (C.obj i))
    (he : ∀ i, Cocart f (e i))
    (nat : ∀ {i j} (t : i ⟶ j), e i ≫ pb f (C.map t) = A.map t ≫ e j) :
    A.lt hf ≈₀ C :=
  ⟨fun i => ladj hf (e i), fun i => (he i).deg.ladj _,
    fun i => (he i).isIso_ladj _, fun t => ((ladj_square hf).mpr (nat t)).symm⟩

theorem lt_id (A : Show I X) : A.lt (.id X) ≈₀ A :=
  via_lt _ (fun i => 𝟙 (A.obj i)) (fun _ => cocart_iso (deg_id _)) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OverBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs

/-!
# Edge operations

An edge operation is defined on the slice of its edge and
connects the fibres at its endpoints. No composition with
other such operators; only with vertex operators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory P3.Vol

variable {P : Probe.{0}} {D I : Type}

/-- Quiver of motion. -/
structure Web (P : Probe.{0}) (D : Type) where
  E : Type
  J : E → ℕ
  p : E → D
  q : E → D
  U : E → P.C

namespace Web

variable (G : Web P D) {X Y Z L : I × D → Ban ℝ P}

abbrev src (x : I × G.E) : I × D := (x.1, G.p x.2)

abbrev dst (x : I × G.E) : I × D := (x.1, G.q x.2)

/-- Vertex operators. -/
abbrev VH (X Y : I × D → Ban ℝ P) :=
  ∀ i, X i ⟶ Y i

/-- Edge operators at a single row. -/
abbrev EH (X Y : D → Ban ℝ P) :=
  ∀ e, (X (G.p e)).over (G.U e) ⟶ (Y (G.q e)).over (G.U e)

/-- Edge operators. -/
abbrev EOp (X Y : I × D → Ban ℝ P) :=
  ∀ x, (X (G.src x)).over (G.U x.2) ⟶ (Y (G.dst x)).over (G.U x.2)

abbrev rerow {K : Type} (r : K → I) {T : Type} (x : K × T) := (r x.1,x.2)

abbrev pull {K : Type} (r : K → I) (f : G.EOp X Y) :
    G.EOp (X ∘ rerow r) (Y ∘ rerow r) := fun x => f (rerow r x)

abbrev here (i : I) (f : G.EOp X Y) :
    G.EH (fun p => X (i,p)) (fun p => Y (i,p)) := fun e => f (i,e)

def batch (β : I → Type) [∀ i, Fintype (β i)]
    (f : G.EOp (X ∘ rerow (Sigma.fst (β := β))) (Y ∘ rerow Sigma.fst)) :
    G.EOp X Y := fun x => ∑ j, f (⟨x.1,j⟩,x.2)

abbrev fee (u : I → ℝ) (x : I × G.E) := |u x.1| + G.J x.2

variable [P.Saturated]

abbrev pre (a : VH X Y) (f : G.EOp Y Z) :
    G.EOp X Z := fun x => (a (G.src x)).over _ ≫ f x

abbrev post (f : G.EOp X Y) (a : VH Y Z) :
    G.EOp X Z := fun x => f x ≫ (a (G.dst x)).over _

abbrev wt (u w : I → ℝ) (f : G.EOp X Y) : Prop :=
  Weight (G.fee u) (w ∘ Prod.fst) f

abbrev vwt (u w : I → ℝ) (a : VH X Y) : Prop :=
  Weight (u ∘ Prod.fst) (w ∘ Prod.fst) a

@[simp] lemma pre_id (f : G.EOp X Y) :
    G.pre (fun _ => 𝟙 _) f = f :=
  funext fun _ => Category.id_comp _

lemma pre_comp (a : VH X Y) (b : VH Y Z) (f : G.EOp Z L) :
    G.pre (fun i => a i ≫ b i) f = G.pre a (G.pre b f) := rfl

section
variable {a b : VH X Y} {f g : G.EOp Y Z}

@[simp] lemma pre_zero_v :
    G.pre (0 : VH X Y) f = 0 :=
  funext fun i => by simp [pre]

@[simp] lemma pre_add_v :
    G.pre (a + b) f = (G.pre a f + G.pre b f) :=
  funext fun i => by simp [pre]

@[simp] lemma pre_sub_v :
    G.pre (a - b) f = (G.pre a f - G.pre b f) :=
  funext fun i => by simp [pre]

@[simp] lemma pre_neg_v :
    G.pre (-a) f = (-G.pre a f) :=
  funext fun i => by simp [pre]

@[simp] lemma pre_zero_e :
    G.pre a (0 : G.EOp Y Z) = 0 :=
  funext fun i => by simp [pre]

@[simp] lemma pre_add_e :
    G.pre a (f + g) = (G.pre a f + G.pre a g) :=
  funext fun i => by simp [pre]

@[simp] lemma pre_sub_e :
    G.pre a (f - g) = (G.pre a f - G.pre a g) :=
  funext fun i => by simp [pre]

@[simp] lemma pre_neg_e :
    G.pre a (-f) = (-G.pre a f) :=
  funext fun i => by simp [pre]

end

@[simp] lemma post_id (f : G.EOp X Y) :
    G.post f (fun _ => 𝟙 _) = f :=
  funext fun _ => Category.comp_id _

lemma post_comp (f : G.EOp X Y) (a : VH Y Z) (b : VH Z L) :
    G.post f (fun i => a i ≫ b i) = G.post (G.post f a) b := rfl

section
variable {a b : VH Y Z} {f g : G.EOp X Y}

@[simp] lemma post_zero_v :
    G.post f (0 : VH Y Z) = 0 :=
  funext fun i => by simp [post]

@[simp] lemma post_add_v :
    G.post f (a + b) = (G.post f a + G.post f b) :=
  funext fun i => by simp [post]

@[simp] lemma post_sub_v :
    G.post f (a - b) = (G.post f a - G.post f b) :=
  funext fun i => by simp [post]

@[simp] lemma post_neg_v :
    G.post f (-a) = (-G.post f a) :=
  funext fun i => by simp [post]

@[simp] lemma post_zero_e :
    G.post (0 : G.EOp X Y) a = 0 :=
  funext fun i => by simp [post]

@[simp] lemma post_add_e :
    G.post (f + g) a = (G.post f a + G.post g a) :=
  funext fun i => by simp [post]

@[simp] lemma post_sub_e :
    G.post (f - g) a = (G.post f a - G.post g a) :=
  funext fun i => by simp [post]

@[simp] lemma post_neg_e :
    G.post (-f) a = (-G.post f a) :=
  funext fun i => by simp [post]

end

lemma pre_post (a : VH X Y) (f : G.EOp Y Z) (b : VH Z L) :
    G.post (G.pre a f) b = G.pre a (G.post f b) := rfl

/-- A web of masks on W. -/
structure Cast (W : Ban ℝ P) where
  m : G.EH (fun _ => W) (fun _ => W)
  tame : Weight (fun e => (G.J e : ℝ)) 0 m

end Web
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

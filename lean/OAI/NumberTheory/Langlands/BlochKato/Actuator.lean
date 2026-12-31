module

public import OAI.NumberTheory.Langlands.Mark.Circuit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps
public import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Internal marker-circuit gates in a predicate space

Each gate is given by the graph of an isomorphism. We do *not* incorporate
the assumption that gates corresponding to marker wire permutations act
like those permutations. That property (`Exact`) does not in general persist
upon passing to a larger space.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Mark ArithmeticIntersections.Packet

structure Actuator (S : Space) where
  graph : Circuit → (a : Mat) → S.pred (bip a a)
  one (a) : graph 1 a = S.graph (aid a)
  mul (c d a) : graph (c * d) a = S.seq (graph d a) (graph c a)
  nat (c) {a b} (f : Mor a b) :
    S.seq (graph c a) (S.graph f) = S.seq (S.graph f) (graph c b)
  conj (g : Sym) (c d : Circuit) (h : ∀ x : Config, g • c x = d (g • x)) (a) :
    g • graph c a = graph d a

namespace Actuator

variable {S T U : Space} (A : Actuator S) {a b : Mat}

@[ext] theorem ext {A B : Actuator S} (h : ∀ c i, A.graph c i = B.graph c i) : A = B := by
  cases A; cases B; congr; exact funext fun c => funext (h c)

private theorem image_seq {d : Mat} (P : S.pred (bip a b)) (Q : S.pred (bip b d)) (x : S.pred a) :
    S.image (S.seq P Q) x = S.image Q (S.image P x) := by
  simp only [pp_chase]
  intro z; constructor
  · rintro ⟨u,hx,y,hp,hq⟩; exact ⟨y,⟨u,hx,hp⟩,hq⟩
  · rintro ⟨y,⟨u,hx,hp⟩,hq⟩; exact ⟨u,hx,y,hp,hq⟩

private theorem image_graph (f : Mor a b) (x : S.pred a) :
    S.image (S.graph f) x = S.map f x := by
  simp [pp_chase]

theorem image_one (x : S.pred a) : S.image (A.graph 1 a) x = x := by
  rw [one, image_graph, S.map_aid]

theorem image_mul (c d) (x : S.pred a) :
    S.image (A.graph (c * d) a) x = S.image (A.graph c a) (S.image (A.graph d a) x) := by
  rw [mul, image_seq]

theorem image_map (c) (f : Mor a b) (x : S.pred a) :
    S.image (A.graph c b) (S.map f x) = S.map f (S.image (A.graph c a) x) := by
  rw [← image_graph, ← image_seq, ← nat, image_seq, image_graph]

theorem image_mono (c) : Monotone (S.image (A.graph c a)) :=
  fun _ _ h => S.map_mono _ (inf_le_inf le_rfl (S.pre_mono _ h))

theorem image_le_image (c) (x y : S.pred a) :
    S.image (A.graph c a) x ≤ S.image (A.graph c a) y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => A.image_mono c h⟩
  simpa only [← image_mul, inv_mul_cancel, image_one] using A.image_mono c⁻¹ h

def iso (c : Circuit) (a : Mat) : S.pred a ≃o S.pred a where
  toFun := S.image (A.graph c a)
  invFun := S.image (A.graph c⁻¹ a)
  left_inv x := by rw [← image_mul, inv_mul_cancel, image_one]
  right_inv x := by rw [← image_mul, mul_inv_cancel, image_one]
  map_rel_iff' := A.image_le_image c _ _

/-- Action of marker circuits on the predicate system. -/
def act (c : Circuit) : S.Hom S where
  app {a} := S.image (A.graph c a)
  app_top := (A.iso c _).map_top
  app_bot := (A.iso c _).map_bot
  app_sup := (A.iso c _).map_sup
  app_inf := (A.iso c _).map_inf
  app_map := A.image_map c
  app_pre {a b} f y := by
    apply eq_of_forall_le_iff
    intro x
    obtain ⟨x,rfl⟩ := (A.iso c a).surjective x
    change S.image (A.graph c a) x ≤ _ ↔ S.image (A.graph c a) x ≤ _
    rw [image_le_image, ← S.map_le_iff, ← S.map_le_iff, ← image_map, image_le_image]

theorem act_eq (c) (x : S.pred a) :
    A.act c x = S.image (A.graph c a) x := rfl

theorem iso_apply (c) (x : S.pred a) : A.iso c a x = A.act c x := rfl

@[simp] theorem act_one (x : S.pred a) : A.act 1 x = x := A.image_one x

theorem act_mul (c d) (x : S.pred a) : A.act (c * d) x = A.act c (A.act d x) :=
  A.image_mul c d x

@[simp] theorem act_inv_act (c) (x : S.pred a) : A.act c⁻¹ (A.act c x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] theorem act_act_inv (c) (x : S.pred a) : A.act c (A.act c⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem conj_act (g : Sym) (c d : Circuit) (h : ∀ x : Config, g • c x = d (g • x))
    (x : S.pred a) : g • A.act c x = A.act d (g • x) := by
  change S.rename g (S.image (A.graph c a) x) = S.image (A.graph d a) (S.rename g x)
  rw [(S.rename g).app_image, ← A.conj g c d h]
  rfl

/-- Compatibility with finite marker wire permutations. -/
def Exact : Prop :=
  ∀ (s : Set Wire) (_ : s.Finite) (_ : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (_ : ∀ w, w ∉ s → g • w = w)
    (c : Circuit) (_ : ∀ q : Config, g • q = c q) {a} (x : S.pred a),
    g • x = A.act c x

def Flat (h : S.Gauge) : Prop :=
  ∀ c a, h (A.graph c a) = 0

/-- Push action to a larger space. Does not generally preserve `Exact`. -/
def map (e : S.NomEmb T) : Actuator T where
  graph c a := e (A.graph c a)
  one a := by rw [A.one, e.toHom.app_graph]
  mul c d a := by rw [A.mul, e.toHom.app_seq]
  nat c {_ _} f := by
    simpa only [e.toHom.app_seq, e.toHom.app_graph] using congrArg e.app (A.nat c f)
  conj g c d h a := by rw [← e.app_smul, A.conj g c d h]

@[simp] theorem graph_map (e : S.NomEmb T) (c a) :
    (A.map e).graph c a = e (A.graph c a) := rfl

@[simp] theorem act_map (e : S.NomEmb T) (c) (x : S.pred a) :
    (A.map e).act c (e x) = e (A.act c x) := by
  rw [act_eq, act_eq, graph_map, e.toHom.app_image]

theorem exact_of_map (e : S.NomEmb T) (h : (A.map e).Exact) : A.Exact := by
  intro s hs hm g hg c hc a x
  apply e.injective
  rw [e.app_smul, ← act_map]
  exact h s hs hm g hg c hc _

@[simp] theorem map_id : A.map (MobilePP.NomEmb.id S.toMobilePP) = A := rfl

theorem map_map (e : S.NomEmb T) (f : T.NomEmb U) :
    (A.map e).map f = A.map (f.comp e) := rfl

@[simp] theorem map_inj (B : Actuator S) (e : S.NomEmb T) :
    A.map e = B.map e ↔ A = B :=
  ⟨fun h => ext fun c a => e.injective (congrArg (fun t => t.graph c a) h), fun h => h ▸ rfl⟩

variable (e : T.NomEmb S) (h : ∀ c a, ∃ x, e x = A.graph c a)

def pull : Actuator T where
  graph c a := (h c a).choose
  one a := e.injective (by rw [(h ..).choose_spec, e.toHom.app_graph, A.one])
  mul c d a := e.injective (by
    rw [(h ..).choose_spec, e.toHom.app_seq, (h ..).choose_spec, (h ..).choose_spec, A.mul])
  nat c {_ _} f := e.injective (by
    rw [e.toHom.app_seq, e.toHom.app_seq, (h ..).choose_spec, (h ..).choose_spec,
        e.toHom.app_graph, A.nat])
  conj g c d hj a := e.injective (by
    rw [e.app_smul, (h ..).choose_spec, (h ..).choose_spec, A.conj g c d hj])

@[simp] theorem app_graph_pull (c a) :
    e ((A.pull e h).graph c a) = A.graph c a := (h c a).choose_spec

@[simp] theorem map_pull : (A.pull e h).map e = A := ext (A.app_graph_pull e h)

@[simp] theorem app_act_pull (c) (x : T.pred a) :
    e ((A.pull e h).act c x) = A.act c (e x) := by rw [← act_map, map_pull]

theorem exact_pull (ha : A.Exact) : (A.pull e h).Exact :=
  exact_of_map _ e (by rwa [map_pull])

end Actuator
end OAI.NumberTheory.Langlands.BlochKato

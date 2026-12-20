module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.RankCircuits.HX.DescPi
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.Arrow.Subaction

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y : C.Obj}
theorem Links.kernel {f : X ⟶ₕ Y} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : f.Links a b) (hf : f.Bijective) :
    a.ker.dim = b.ker.dim := by
  rw [← hf.1.dim_image]; congr 1
  ext y
  rw [mem_image,mem_ker]
  simp only [mem_ker]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← h.app,hx,apply_zero]
  · obtain ⟨x,rfl⟩ := hf.2 y
    intro e
    refine ⟨x,hf.1 ?_,rfl⟩
    rw [h.app,e,apply_zero]

variable (I : NSA.Obj.{0}) [G.Small I]

/-- Repetition as a block matrix. -/
abbrev many (a : X ⟶ₕ Y) := Hom.block (fun _ : I => a)

@[simp] theorem eval_many (a : X ⟶ₕ Y) {s} (x : (Πₕ _ : I, X).El s) (i) :
    (many I a x).eval i = a (x.eval i) := Hom.eval_block (g:=fun _ => a)

theorem Links.many_maps {a : X ⟶ₕ X} {b : Y ⟶ₕ Y} {f : X ⟶ₕ Y}
    (h : f.Links a b) : (many I f).Links (many I a) (many I b) := by
  unfold Links; ext; simp [h.app]

theorem Links.many_pi {f : I → X ⟶ₕ Y} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : ∀ i, (f i).Links a b) (hf : Legal f := by legal) :
    (Hom.pi f).Links a (many I b) := by
  unfold Links; ext x i; simp (disch := licit) [(h i).app]

theorem kernel_many (a : X ⟶ₕ Y) :
    (many I a).ker.dim = G.res (hcard I) * a.ker.dim := by
  rw [many, ker_block (g:=fun _ => a), Obj.Sub.dim_pi (fun _ => a.ker), Scale.sum_const]

instance [X.Lucid] : Lucid (no_index (Πₕ _ : I, X)) := ⟨by
  rw [pi_den,Lucid.den]; simp⟩

instance [X.Whole] : Whole (no_index (Πₕ _ : I, X)) where
  le U := by
    rw [pi_num (by legal)]
    apply Zone.le_iff.mpr
    intro x hx
    rw [Zone.mem_pi]
    intro i
    exact Whole.le X _ (Zone.act_mem_image (Knobs.eval _ i) hx)

variable [X.Whole] [Y.Whole]

theorem byMap_many (f : kx.Arr X.wire Y.wire) :
    (Πₕ _ : I, X).byMap (Πₕ _ : I, Y) (Knobs.block fun _ => f) =
      many I (X.byMap Y f) :=
  Descends.hom_block (fun _ => X.descends Y f)

theorem byMap_pair {Z : C.Obj} [Z.Whole]
    (i : kx.Arr X.wire Y.wire) (j : kx.Arr X.wire Z.wire) :
    X.byMap _ (i.pair j) = (X.byMap Y i).pair (X.byMap Z j) := by
  apply Hom.ext; intro; apply El.raw_inj.mp; simp

theorem weight_many (a : X ⟶ₕ Y) {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (h : w a.graph.zone = 0) :
    w (many I a).graph.zone = 0 := by
  let p := (Knobs.block fun _ : I => Knobs.fst X.wire Y.wire).pair
      (Knobs.block fun _ : I => Knobs.snd X.wire Y.wire)
  let u := many I (Hom.fst X Y)
  let v := many I (Hom.snd X Y)
  have wire : (Πₕ _ : I, X ×ₕ Y).byMap _ p = u.pair v := by
    unfold p
    rw [byMap_pair,byMap_many,byMap_many]
    rfl

  let Gs := Obj.Sub.pi fun _ : I => a.graph
  have e : (many I a).graph = (u.pair v).image Gs := by
    ext x
    rw [mem_image]
    constructor
    · intro hx
      have t : many I a x.fst = x.snd := by simpa using hx
      refine ⟨El.pi (fun i => (x.fst.eval i).pair (x.snd.eval i)), ?_, ?_⟩
      · rw [Obj.Sub.mem_pi]
        intro i
        simpa (disch := licit) using congrArg (fun y => y.eval i) t
      · apply El.ext <;> ext <;> simp (disch := licit) [u,v]
    · rintro ⟨y,hy,rfl⟩
      suffices many I a (u y) = v y by simpa using this
      rw [Obj.Sub.mem_pi] at hy
      ext i
      simpa [u,v] using hy i
  rw [e,← wire,zone_byMap_image]
  refine le_antisymm ((hw.image_le _ _).trans ?_) (hw.nonneg _)
  rw [Obj.Sub.zone_pi (U:=fun _ : I => a.graph), hw.pi (fun _ : I => a.graph.zone)]
  simp [h]

end OAI.NumberTheory.RankCircuits.HX.Hom

namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X : C.Obj}
variable {e : ★(Env)} {S : ★(Stock e.d)} (a : Action e S X)
variable (I : NSA.Obj.{0}) [G.Small I]

/-- Repeat a housing action. -/
def many : Action e S (Πₕ _ : I, X) where
  scalar s := Hom.many I (a.scalar s)
  gate t := Hom.many I (a.gate t)
  legal_scalar := by unfold Hom.many; legal
  legal_gate := by unfold Hom.many; legal
  identity := by ext; simp [a.identity]
  mul f g := by rw [a.mul f g]; ext; simp
  add_scalar f g h := by rw [a.add_scalar f g h]; ext; simp
  add_gate f g h := by rw [a.add_gate f g h]; ext; simp
  post f g := by rw [a.post f g]; ext; simp
  pre f g := by rw [a.pre f g]; ext; simp
  missing f g := by rw [a.missing f g]; ext; simp
  square f g h i j := by
    ext x k; simpa using Hom.congr (a.square f g h i j) (x.eval k)

theorem atKey_many (k) : (a.many I).atKey k = Hom.many I (a.atKey k) := by
  cases k <;> rfl

end OAI.NumberTheory.EllipticRank.Housing.Action

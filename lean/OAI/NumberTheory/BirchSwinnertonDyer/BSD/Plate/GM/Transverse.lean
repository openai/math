module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Horizontal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Rank
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# From the specialization sequence to transversality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GM

open Sheaf Function Filter _root_.Topology Topology

section

variable {Y : Type} [TopologicalSpace Y]
    {E D : DG} [Module ℂ E] [Module ℂ D]

/-- A strict period map to a target cohomology. -/
structure Bridge (B : Sheaf Y) [∀ y, Module ℂ (B.stalk y)] [B.Linear ℂ]
    (E : DG) [Module ℂ E] where
  map : B.RΓ.H.Hom E
  lin : map.Linear ℂ
  inj (p : ℤ) : Injective (map.comp (B.tail p).ι.RΓ.H)

namespace Bridge

variable {B : Sheaf Y} [∀ y, Module ℂ (B.stalk y)] [B.Linear ℂ]
    (b : Bridge B E)

def tail (p : ℤ) : (B.tail p).sheaf.RΓ.H.Hom E :=
  b.map.comp (B.tail p).ι.RΓ.H

lemma lin_tail (p) : (b.tail p).Linear ℂ :=
  b.lin.comp ((B.tail p).ι_linear ℂ).RΓ.H

def step (p : ℤ) : E.Sub :=
  (b.tail p).range

instance (p) : (b.step p).Linear ℂ := (b.lin_tail p).linear_range

def post {f : E.Hom D} (l : f.Linear ℂ) (h : Bijective f) : Bridge B D where
  map := f.comp b.map
  lin := l.comp b.lin
  inj p := h.1.comp (b.inj p)

lemma balanced_post [E.Linear ℂ] [D.Linear ℂ] (hb : Balanced b.step)
    {f : E.Hom D} (l : f.Linear ℂ) (h : Bijective f) :
    Balanced (b.post l h).step := by
  apply hb.transfer f l h
  intro p x
  change (∃ y, f (b.tail p y) = f x) ↔ ∃ y, b.tail p y = x
  exact exists_congr fun _ => h.1.eq_iff

end Bridge
end

variable {X : Type} [TopologicalSpace X] {A : Sheaf X} [∀ x, Module ℂ (A.stalk x)]
    {w : Wing A}
    {U : Set ℂ} {Y : U → Type} [∀ z, TopologicalSpace (Y z)]
    {j : ∀ z, CMap (Y z) X} {B : ∀ z, Sheaf (Y z)}
    [∀ z y, Module ℂ ((B z).stalk y)] [∀ z, (B z).Linear ℂ]

structure Deck (w : Wing A) (j : ∀ z, CMap (Y z) X)
    (B : ∀ z, Sheaf (Y z)) [∀ z y, Module ℂ ((B z).stalk y)] where
  ev (z) : w.Q.Map (j z) (B z)
  T : w.Q.Hom w.Q
  lin (z) : (ev z).Linear ℂ
  lin_T : T.Linear ℂ
  spec (z : U) : Spec T z (ev z)
  small (p) : CountableRank ℂ (w.Q.tail p).sheaf.RΓ.H

namespace Deck

variable {E : DG} [Module ℂ E]
    (d : Deck w j B)

def eval {z} (b : Bridge (B z) E) : w.Q.RΓ.H.Hom E :=
  b.map.comp (d.ev z).RΓ.H

def lift (p : ℤ) {z} (b : Bridge (B z) E) :
    (w.Q.tail p).sheaf.RΓ.H.Hom E :=
  (b.tail p).comp ((d.ev z).tail p).RΓ.H

lemma lin_lift (p : ℤ) {z} (b : Bridge (B z) E) :
    (d.lift p b).Linear ℂ :=
  (b.lin_tail p).comp ((d.lin z).tail p).RΓ.H

lemma eval_tail (p) {z} (b : Bridge (B z) E) (x) :
    d.eval b ((w.Q.tail p).ι.RΓ.H x) = d.lift p b x :=
  congrArg b.map (hyper_square (w.Q.tail p).ι (d.ev z)
    ((d.ev z).tail p) ((B z).tail p).ι (fun _ => rfl) (fun _ _ => rfl) x)

lemma mem (p) {z} (b : Bridge (B z) E) (x) :
    d.lift p b x ∈ b.step p :=
  ⟨_, rfl⟩

lemma eigen (p) {z} (b : Bridge (B z) E) (x) :
    d.lift p b ((d.T.tail p).RΓ.H x) = (z:ℂ) • d.lift p b x := by
  simp only [lift, DG.Hom.comp_apply, ((d.spec z).tail p).eigen ((d.lin z).tail p),
    (b.lin_tail p).map_smul]

section

variable (b : ∀ z, Bridge (B z) E)

lemma regular (flows : ∀ (L : E →ₗ[ℂ] ℂ) a,
    Flows w (fun z x => L (d.eval (b z) x)) a) (p) :
    Regular (fun z => (d.lin_lift p (b z)).map) where
  hol L x a := by
    obtain ⟨f,h,_,e⟩ := flows L a ((w.Q.tail p).ι.RΓ.H x)
    refine ⟨f,h,e.mono fun z hz => ?_⟩
    exact hz.trans (congrArg L (eval_tail ..))
  divide a x hx := by
    have eq : ((d.ev a).tail p).RΓ.H x = 0 :=
      (b a).inj p (hx.trans (map_zero ((b a).tail p)).symm)
    obtain ⟨y,rfl⟩ := (((d.spec a).tail p).exact x).mp eq
    refine ⟨y, fun z => ?_⟩
    change d.lift p (b z) ((d.T.tail p).RΓ.H y - (a:ℂ) • y)
      = _ • d.lift p (b z) y
    rw [map_sub,eigen,(d.lin_lift p _).map_smul,sub_smul]

omit [∀ z, (B z).Linear ℂ] in
lemma generic (h : U.Nonempty) (o : IsOpen U) :
    ∃ z, ∀ p, Surjective ((d.ev z).tail p).RΓ.H := by
  have c : (⋃ p, Spec.Bad (d.T.tail p)).Countable :=
    Set.countable_iUnion (fun p => Spec.countable_bad (d.small p) (d.lin_T.tail p))
  obtain ⟨x,hx,ex⟩ := (c.dense_compl ℂ).inter_open_nonempty U o h
  exact ⟨⟨x,hx⟩,fun p => ((d.spec _).tail p).surjective
    (fun hx => ex (Set.mem_iUnion.mpr ⟨p,hx⟩))⟩

lemma surjective [E.Linear ℂ] [Module.Finite ℂ E] (o : IsOpen U) (c : IsPreconnected U)
    (bal : ∀ z, Balanced (b z).step)
    (flows : ∀ (L : E →ₗ[ℂ] ℂ) a, Flows w (fun z x => L (d.eval (b z) x)) a)
    (z p) : Surjective ((d.ev z).tail p).RΓ.H := by
  obtain ⟨g,hg⟩ := d.generic ⟨z,z.prop⟩ o
  have gen := generate o c (fun z => (b z).step) bal
    (fun p z => d.lift p (b z)) (fun p z => d.lin_lift p (b z))
    (d.regular b flows) (fun p z => d.mem p (b z))
    ⟨g,fun p => by
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := hg p x
      exact ⟨y,rfl⟩⟩ z p
  intro y
  obtain ⟨x,hx⟩ := gen _ ⟨y,rfl⟩
  exact ⟨x, (b z).inj p hx⟩

end

section

open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (M : QP R) (σ : Param R U)
    (b : ∀ z, Bridge (B z) (M.B (σ z) ℂ))

def Parallel (V : Type) [AddCommGroup V] [Module ℂ V]
    (L : ∀ z, M.B (σ z) ℂ →ₗ[ℂ] V) : Prop :=
  ∀ (a b : U) (q : Path a b) x, L b (M.motion σ ℂ q x) = L a x

def Moves : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : ∀ z, M.B (σ z) ℂ →ₗ[ℂ] V), Parallel M σ V L →
      ∀ a, Flows w (fun z x => L z (d.eval (b z) x)) a

theorem transverse [∀ z, Module.Finite ℂ (M.B (σ z) ℂ)]
    (o : IsOpen U) [ContractibleSpace U] (h : M.Threaded σ)
    (bal : ∀ z, Balanced (b z).step) (mv : d.Moves M σ b) :
    SwingsWith M σ (fun z => (b z).step) := by
  rintro V _ _ L hl a p _ ⟨x,hx,rfl⟩
  have surj : Surjective ((d.ev a).tail p).RΓ.H := by
    let r (z) : PathQ z a := .mk (PathConnectedSpace.somePath z a)
    have post (z) := h.motionQ_linear ℂ ℂ (r z)
    apply d.surjective (fun z => (b z).post (post z) (h.motionQ_bijective ..))
      o (isPreconnected_iff_preconnectedSpace.mpr inferInstance) (fun z => (b z).balanced_post (bal z) _ _)

    intro l
    have par : Parallel M σ ℂ (fun z => l.comp (post z).map) := by
      intro s t q y
      have e := h.motionQ_trans ℂ (.mk q) (r t)
      rw [Subsingleton.elim ((PathQ.mk q).trans (r t)) (r s)] at e
      exact congrArg l (DFunLike.congr_fun e.symm y)
    have := mv _ par
    exact this
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨f,hf,df,ef⟩ := mv L hl a ((w.Q.tail p).ι.RΓ.H x)
  simp only [Wing.δ_tail, eval_tail] at df ef
  refine ⟨f,ef.self_of_nhds,hf,?_,?_⟩
  · exact ef.mono fun z hz => ⟨_,d.mem p (b z) x,hz.symm⟩
  · exact ⟨_,d.mem _ (b a) _,df.deriv.symm⟩

end

end Deck
end GM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

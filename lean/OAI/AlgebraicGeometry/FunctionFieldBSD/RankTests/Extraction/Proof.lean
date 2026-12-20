module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Near
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Sum

/-!
# Extraction theorem

The filtration step pays stability cost *once*, to move at the root to some fully
glued choice; then pass errors down at zero cost via splitting.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]


namespace Tuple

variable {Λ : Type} {t u v : Tuple k Λ}

theorem Iso.times (h : t.Iso u) (v : Tuple k Λ) : (t.prod v).Iso (u.prod v) := by
  obtain ⟨f,h⟩ := h
  exact ⟨f.prodCongr (.refl k v.V), fun a w => Prod.ext (h a w.1) rfl⟩

theorem Near.pre (h : t.Iso u) {δ} (n : u.Near v δ) : t.Near v δ := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,S,p,d⟩ := n
  refine ⟨e.trans f, S.map e.symm.toLinearMap, ?_, by rwa [e.symm.finrank_map_eq, e.finrank_eq]⟩
  rintro a _ ⟨w, hw, rfl⟩
  simpa [h] using p a w hw

variable (t u v)

def trivial (k : Type) [Field k] (Λ : Type) : Tuple k Λ where
  V := Unit
  op _ := 0

theorem trivial_iso : (t.prod (Tuple.trivial k Λ)).Iso t :=
  ⟨LinearEquiv.prodUnique (M := t.V) (M₂ := Unit), fun _ _ => rfl⟩

theorem prod_comm : (t.prod u).Iso (u.prod t) :=
  ⟨LinearEquiv.prodComm k t.V u.V, fun _ _ => rfl⟩

theorem assoc : ((t.prod u).prod v).Iso (t.prod (u.prod v)) :=
  ⟨LinearEquiv.prodAssoc k t.V u.V v.V, fun _ _ => rfl⟩

theorem copies_sum (I J : Type) [_root_.Finite I] [_root_.Finite J] :
    (t.copies (I ⊕ J)).Iso ((t.copies I).prod (t.copies J)) :=
  ⟨LinearEquiv.sumArrowLequivProdArrow I J k t.V, fun _ _ => rfl⟩

variable {t u v}

theorem SES.times (ex : t.SES u v) (x : Tuple k Λ) :
    t.SES (u.prod x) (v.prod x) := by
  obtain ⟨f, g, hf, hg, i, s, e⟩ := ex
  refine ⟨f.prod (0 : t.V →ₗ[k] x.V), g.prodMap (LinearMap.id (M := x.V)),
    fun a w => Prod.ext (hf a w) (map_zero (x.op a)).symm,
    fun a w => Prod.ext (hg a w.1) rfl,
    fun _ _ h => i (congrArg Prod.fst h), ?_, ?_⟩
  · rintro ⟨v,w⟩
    obtain ⟨v, rfl⟩ := s v
    exact ⟨(v,w), rfl⟩
  · apply le_antisymm
    · rintro ⟨v,w⟩ (h : (g v, w) = (0,0))
      obtain ⟨hv, rfl⟩ := Prod.mk.inj h
      have hv : v ∈ LinearMap.ker g := hv
      rw [e] at hv
      obtain ⟨v, rfl⟩ := hv
      exact ⟨v,rfl⟩
    · rintro _ ⟨v, rfl⟩
      have hv : f v ∈ LinearMap.ker g := by rw [e]; exact ⟨_, rfl⟩
      exact Prod.ext hv rfl

/-- Descend approximability to a positive number of copies of v, allowing spectators. -/
def Desc (u v : Tuple k Λ) : Prop :=
  ∃ (I : Type) (_ : _root_.Finite I) (_ : Nonempty I),
    ∀ {C : Catalog k Λ} {e} {x}, App C e (u.prod x) → App C e ((v.copies I).prod x)

theorem Desc.app (d : u.Desc v) {C : Catalog k Λ} {e}
    (h : App C e u) : App C e v := by
  obtain ⟨I,_,_,d⟩ := d
  exact App.of_copies ((d (h.iso u.trivial_iso.symm)).iso (trivial_iso _))

theorem swap {C : Catalog k Λ} {e}
    (h : App C e (t.prod (u.prod v))) : App C e (u.prod (t.prod v)) :=
  ((h.iso (assoc ..).symm).iso ((prod_comm ..).times v)).iso (assoc ..)

theorem Desc.ses {w} (l : t.Desc w) (r : v.Desc w) (ex : t.SES u v) :
    u.Desc w := by
  obtain ⟨I,_,_,l⟩ := l
  obtain ⟨J,_,_,r⟩ := r
  refine ⟨I ⊕ J, inferInstance, inferInstance, fun {C e x} h => ?_⟩
  have h' := swap (r (swap (l (h.split (ex.times x)))))
  exact (h'.iso (assoc ..).symm).iso ((w.copies_sum I J).symm.times x)

end Tuple
namespace Code
open Setup

variable {d : ℕ} {q : Setup d} {A D E : Code k d} {r : ℕ}


theorem of_layer (h : A.Size q r) (layer : A.Layer q) : A.Good q r where
  toSize := h
  lifts l al v := by
    have aux (j) (hj : j ≤ q.m) (w : ∀ i, A.J i) :
        ∃ s, ∀ i, A.ev i s - ((A.corner i).x ^ j) (w i) ∈ (A.corner i).stair (l i) := by
      induction hj using Nat.decreasingInduction generalizing w with
      | self => exact ⟨0, fun i => by simp [(h.laws i).x_nil]⟩
      | of_succ j hj ih =>
        obtain ⟨s, hs⟩ := layer j hj (fun i => l i ⟨j,hj⟩) (al.fits _) w
        have step i : ∃ x, A.ev i s - ((A.corner i).x ^ j) (w i) -
            ((A.corner i).x ^ (j+1)) x ∈ (A.corner i).stair (l i) := by
          obtain ⟨_, ⟨x, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.mp (hs i)
          refine ⟨x, ?_⟩
          rw [← e, add_sub_cancel_left]
          exact Corner.stair_contains _ ⟨j,hj⟩ hy
        choose x hx using step
        obtain ⟨t, ht⟩ := ih x
        refine ⟨s - t, fun i => ?_⟩
        rw [map_sub, sub_right_comm]
        simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (hx i) (ht i)
    simpa using aux 0 (Nat.zero_le _) v

theorem Iter.good {n} (ha : A.Good q r) (h : A.Iter q n D) : D.Good q (n*r) := by
  induction h with
  | one f hf => simpa using hf.direct.good (fun _ => ha)
  | add _ _ ext laws il ir => rw [add_mul]; exact ext.good il ir laws

theorem Iter.desc {n} (h : A.Iter q n D) (F : A.Frame q) :
    ∃ G : D.Frame q, G.tuple.Desc F.tuple := by
  induction h with
  | one f hf =>
    obtain ⟨G,h⟩ := hf.direct.frame (fun _ => F)
    exact ⟨G, Unit, inferInstance, inferInstance, fun a => a.iso (h.symm.times _)⟩
  | add _ _ ext laws il ir =>
    obtain ⟨G,l⟩ := il
    obtain ⟨H,r⟩ := ir
    obtain ⟨P,ex⟩ := ext.frame G H laws
    exact ⟨P,l.ses r ex⟩

/-- Default outside good codes. -/
def extract (q : Setup d) (A : Code k d) : Tuple k q.Λ := by
  classical
  exact if h : Nonempty (A.Frame q) then h.some.tuple else Tuple.trivial ..

variable [Infinite k]

theorem Good.extract_spec (ha : A.Good q r) :
    ∃ F : A.Frame q, extract q A = F.tuple :=
  ⟨ha.frame.some, by unfold extract; rw [dite_eq_left ha.frame]⟩

theorem extractor : Nonempty (Extractor k q) := by
  classical
  refine ⟨⟨extract q, fun ha => ?_, fun ha => ?_, fun ha hd h => ?_, ?_, fun ha h a => ?_⟩⟩
  · obtain ⟨F,e⟩ := ha.extract_spec
    rw [e]
    exact ha.sq_dim q.root
  · obtain ⟨F,e⟩ := ha.extract_spec
    rw [e]
    exact F.frames
  · obtain ⟨F,e⟩ := ha.extract_spec
    obtain ⟨G,e'⟩ := hd.extract_spec
    rw [e,e']
    exact F.near_of_agrees ha hd h G
  · intro I _ A r h
    choose F e using fun i => (h i).extract_spec
    obtain ⟨G,iso⟩ := (direct_pi A).frame F
    obtain ⟨H,e'⟩ := ((direct_pi A).good h).extract_spec
    rw [funext e, e']
    exact Tuple.Near.pre iso (G.near H)
  · obtain ⟨F,e⟩ := ha.extract_spec
    obtain ⟨G,e'⟩ := (h.good ha).extract_spec
    rw [e'] at a
    rw [e]
    obtain ⟨H,d⟩ := h.desc F
    exact d.app (a.near (G.near H) le_rfl)

end Code

instance : Extraction where
  of_layer := Code.of_layer
  ext := Code.Ext.good
  iter := Code.Iter.good
  pi h := by classical exact (Code.direct_pi _).good h
  extractor _ _ _ _ _ := Code.extractor

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding

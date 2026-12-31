module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Flatiron
public import OAI.NumberTheory.Langlands.BlochKato.TP.Eye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.PopMatrix

/-!
# Postcomposing graph-span classes with a detector
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function DC Studio Scale Studio.Fabric Studio.Fabric.Op

variable {E : Point} {ι J Z : Type} [Fintype ι] [Fintype J]
variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {U P X : Hull E I K}
variable {s t : Set (HD I K)} {d e : HD I K} {i : ℤ}
variable {a r p : HD I K}

namespace Hull

/-- Restrict then apply detector matrix. -/
def ping (X : Hull E I K) (f : Matrix Z J (X.F.Op X.F t p)) (sub : s ⊆ t)
    (de : d+p ≤ e) (i : ℤ) :
    (J → X.co s d i) →ₗ[E.R] (Z → X.co t e i) :=
  mh f i de ∘ₗ LinearMap.piMap (fun _ => (X.F.res sub d).H i)

/-- Detector is injective on the singleton image. -/
def Clear (X : Hull E I K) (f : Matrix Z J (X.F.Op X.F t p)) (sub : s ⊆ t)
    (de : d+p ≤ e) (i : ℤ) : Prop :=
  ∀ v, (∀ j, v j ∈ X.dot s d i) → X.ping f sub de i v = 0 → v = 0

abbrev echo (X : Hull E I K) (f : Matrix Z J (X.F.Op X.F t p))
    (g : Matrix J ι (X.F.Op X.F {a} r)) :=
  mcomp (mcut f (Set.subset_insert a t)) (mcut g (layer a t))

variable (X) (f : Matrix Z J (X.F.Op X.F t p)) (sub : s ⊆ t) (de : d+p ≤ e)

theorem ping_act (h : I.Mix) (hs : Spread h t) (hd : Laid h d) (he : Laid h e)
    (st : ∀ j k, (f j k).Stirs X.spin X.spin h) (v : J → X.co s d i) (l : Z) :
    X.ping f sub de i (fun j => (X.spin.act h s d).H i (v j)) l =
      (X.spin.act h t e).H i (X.ping f sub de i v l) := by
  simp only [ping, LinearMap.comp_apply, mh_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((f l j).map de).H i ((X.F.res sub d).H i ((X.spin.act h s d).H i _)) = _
  rw [← square_H (X.spin.act_res sub hs hd), (st l j).H _ hd he]
  rfl

theorem ping_mpop (g : Matrix J ι (X.F.Op X.F {a} r))
    (u : X.F.Monic s a) (v : X.F.Monic t a) (i x) (l : Z) :
    X.ping f sub de i (mpop g s d i x) l =
      X.F.delta t (insert a t) e (e+a) (i-1) i
        (mh (X.echo f g) (i-1) (dues de r a)
          (fun n => (X.F.res (Set.insert_subset_insert sub) _).H (i-1) (x n)) l) := by
  have eq := mpop_hop g u v (d := d) (.cut sub) (.cut sub) i x
  rw [echo, ← mh_mpop f g v v i de]
  have h := congrArg (fun y => mh f i de y l) eq.symm
  exact h

end Hull

namespace Dock

/-- Pairing-preservation for an operator family after final Mix. -/
def Linked (m : Dock U P X)
    (f : P.F.Op P.F s r) (g : X.F.Op X.F s r) (h : I.Mix)
    (de : d+r ≤ e) (i : ℤ) : Prop :=
  ∀ v w, m.Pair v w → m.Pair
    ((P.spin.act h s e).H i ((f.map de).H i v))
    ((X.spin.act h s e).H i ((g.map de).H i w))

theorem linked_matrix {m : Dock U P X} {h : I.Mix} (de : d+r ≤ e)
    (f : Matrix Z ι (P.F.Op P.F s r)) (g : Matrix Z ι (X.F.Op X.F s r))
    (lk : ∀ j k, m.Linked (f j k) (g j k) h de i)
    (v : ι → P.co s d i) (w : ι → X.co s d i) (pair : ∀ j, m.Pair (v j) (w j)) (j : Z) :
    m.Pair ((P.spin.act h s e).H i (mh f i de v j))
      ((X.spin.act h s e).H i (mh g i de w j)) := by
  rw [mh_apply, mh_apply, map_sum, map_sum]
  exact Pair.sum _ _ _ (fun k => lk j k _ _ (pair k))

end Dock

namespace Rack

variable {m : Dock U P X}
  {fp : Matrix Z J (P.F.Op P.F t p)} {fx : Matrix Z J (X.F.Op X.F t p)}
  {π : I.Blocks} {Use : Fabric E.R (HD I K) → Prop}

/-- Conditions at each generator for detector to preserve pairing of the
graph span. Besides flatness and monicity, require the contact equation
in the form of a pairing after final probe summation. -/
structure Hook (m : Dock U P X)
    (Use : Fabric E.R (HD I K) → Prop)
    (gp : Matrix J ι (P.F.Op P.F {a} r)) (gx : Matrix J ι (X.F.Op X.F {a} r))
    (fp : Matrix Z J (P.F.Op P.F t p)) (fx : Matrix Z J (X.F.Op X.F t p))
    (s : Set (HD I K)) (π : I.Blocks) (de : d+p ≤ e) (i : ℤ) : Prop where
  laid : Laid π.ν a
  mono : ∀ F, Use F → F.Monic s a ∧ F.Monic t a
  link : ∀ j k, m.Linked (P.echo fp gp j k) (X.echo fx gx j k) π.ν (dues de r a) (i-1)

variable (hm : m.Rocks Use)
    (sub : s ⊆ t) (de : d+p ≤ e)
    (ht : Spread I.all t) (hd : Laid I.all d) (he : Laid I.all e)
    (st : ∀ j k, (fp j k).Stirs P.spin P.spin I.τ)
    (st' : ∀ j k, (fx j k).Stirs X.spin X.spin I.τ)
include hm ht hd he st st'

theorem Hook.pair {gp : Matrix J ι (P.F.Op P.F {a} r)} {gx : Matrix J ι (X.F.Op X.F {a} r)}
    (h : Hook m Use gp gx fp fx s π de i) (v w) (pair : ∀ j, m.Pair (v j) (w j)) (j) :
    m.Pair (P.ping fp sub de i (P.take gp s d i v) j)
      (X.ping fx sub de i (X.take gx s d i w) j) := by
  change m.Pair (P.ping fp sub de i
    (fun j => (P.spin.act I.τ s d).H i (mpop gp s d i v j)) j)
    (X.ping fx sub de i
    (fun j => (X.spin.act I.τ s d).H i (mpop gx s d i w j)) j)
  rw [P.ping_act _ _ _ _ (ht.of_all _) (hd.of_all _) (he.of_all _) st,
    X.ping_act _ _ _ _ (ht.of_all _) (hd.of_all _) (he.of_all _) st']
  apply Dock.pair_τ_of_ν hm π ht he
  obtain ⟨mp,np⟩ := h.mono _ hm.pUse
  obtain ⟨mx,nx⟩ := h.mono _ hm.xUse
  obtain ⟨_,nu⟩ := h.mono _ hm.uUse
  have ht' := ht.of_all π.ν
  have he' := he.of_all π.ν
  rw [P.ping_mpop _ _ _ _ mp np, X.ping_mpop _ _ _ _ mx nx,
    P.spin.act_delta ht' (.insert h.laid ht') he' (he'.add h.laid),
    X.spin.act_delta ht' (.insert h.laid ht') he' (he'.add h.laid)]
  refine Dock.Pair.delta ?_ (nu.pierce.row rfl) (np.pierce.row rfl)
    (nx.pierce.row rfl) (sub_add_cancel ..)
  exact Dock.linked_matrix _ _ _ h.link _ _ (fun k => (pair k).res _) j

theorem pings (k : Rack ι J m)
    (hook : ∀ A, k.allowed A → Hook m Use (k.gmP A) (k.gmX A) fp fx s π de i)
    {v w} (h : (v,w) ∈ k.gamma s d i) (j) :
    m.Pair (P.ping fp sub de i v j) (X.ping fx sub de i w j) := by
  rw [← m.mem_relation]
  refine k.span (x := (v,w)) (fun z =>
    (P.ping fp sub de i z.1 j, X.ping fx sub de i z.2 j) ∈ m.relation t e i)
    ?_ ?_ ?_ h
  · rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    exact add_mem hx hy
  intro A ha z
  exact m.mem_relation.mpr ((hook A ha).pair hm sub de ht hd he st st'
    (fun j => m.pH _ _ _ (z j)) _ (fun j => m.paired (z j)) j)

theorem ignite (k : Rack ι J m)
    (hook : ∀ A, k.allowed A → Hook m Use (k.gmP A) (k.gmX A) fp fx s π de i)
    {A} (ha : k.allowed A)
    (hs : Spread I.all s) (h : Tie E (P.dot s d i) (X.dot s d i))
    (bot : Pier Use (insert (k.cut A) s) (d-k.r+k.cut A) (i-1))
    (top : Pier Use t e i)
    (ep : k.Epic A s d i)
    (clear : X.Clear fx sub de i) : k.Connect s d i ∧ k.Ports s d i := by
  apply k.establish hs hd h (k.onto ha hs hd (hm.surj bot) ep)

  intro w hw
  refine clear _ (k.dots hs hd hw).2 (funext fun j => ?_)
  exact (k.pings hm sub de ht hd he st st' hook hw j).mono hm top (by simp)

end Rack
end OAI.NumberTheory.Langlands.BlochKato.TP.CX

module

public import OAI.Geometry.Langlands.EF.Shrink.ShapeAPI
public import OAI.Geometry.Langlands.EF.Shrink.Basket.Operations

/-!
# Fusion wiring

Original strands (joint and supply messages) are to be assigned injectively
as either released or hidden. A port at a new site refers to a released
incoming/outgoing slot or to a hidden slot there.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

open Function

variable {d k d' s : ℕ} {G : Base d k}

namespace Basket

theorem Reach.extend {A B C : Basket d k} {i : ∀ G, A.Obj G → B.Obj G}
    {f : ∀ G, A.Obj G → C.Obj G} {g : ∀ G, B.Obj G → C.Obj G}
    (hi : A.Reach B i) (inj : ∀ G, Injective (i G))
    (hf : A.Reach C f) (hg : B.Reach C g) :
    B.Reach C (fun G => Function.extend (i G) (f G) (g G)) := by
  classical
  have hn := hi.range.map Not
  apply Reach.partition hi (B.reach_sub_val hn)
  · intro G
    let p := fun b => b ∈ Set.range (i G)
    let e : A.Obj G ⊕ {b // ¬p b} ≃ B.Obj G :=
      (Equiv.sumCongr (Equiv.ofInjective (i G) (inj G)) (Equiv.refl _)).trans (Equiv.sumCompl p)
    convert e.bijective using 1
    ext (a | b) <;> rfl
  · exact hf.congr fun G a => ((inj G).extend_apply ..).symm
  · exact (hg.comp (B.reach_sub_val hn)).congr fun _ b => (extend_apply' _ _ _ b.property).symm

end Basket

namespace Shape

variable (S : Shape d k d' s) (b : Bool)

abbrev joints (_ : Shape d k d' s) := (Basket.oldArc d k).prod (Fin (s + 1))
abbrev strands := S.joints.sum S.pat.supplies

abbrev Joint (G) := S.joints.Obj G
abbrev Strand (G) := S.strands.Obj G

/-- Site of each endpoint of a supply; unique site of each joint
(ignoring `z`). -/
def strandSite (z : Bool) : S.Strand G → S.New G :=
  Sum.elim (S.meet b G) (fun u => S.place b G (S.pat.sport u z))

theorem reach_strandSite (z : Bool) :
    S.strands.Reach S.out (fun _ => S.strandSite b z) :=
  (S.reach_meet b).sumElim ((S.reach_place b).comp (S.pat.reach_sport z))

/-- The released strands. -/
def exposed (u : S.pat.Kept b G) : S.Strand G := Sum.inr (S.pat.forget u)

theorem exposed_injective : Injective (S.exposed b (G := G)) := by
  rintro ⟨t, x⟩ ⟨t', y⟩ e
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj e)
  cases Subtype.ext (eq_of_heq h)
  rfl

theorem reach_exposed :
    (S.pat.kept b).Reach S.strands (fun _ => S.exposed b) :=
  (S.joints.reach_inr _).comp (S.pat.reach_forget b)

theorem site_same (w : S.Strand G) (hw : w ∉ Set.range (S.exposed b)) :
    S.strandSite b false w = S.strandSite b true w := by
  rcases w with j | u
  · rfl
  · refine S.internal _ _ _ ?_
    by_contra! h
    exact hw ⟨⟨u.1, u.2, by simpa [Pattern.keep] using h⟩, rfl⟩

/-- Finite local slots allowing non-released strands to be hidden at their site. -/
structure Loom where
  Hidden : Type
  [fin : Fintype Hidden]
  code : ∀ G, S.Strand G → Hidden
  here : S.strands.Here code
  uniq {G : Base d k} {w w' : S.Strand G} :
    S.strandSite b false w = S.strandSite b false w' → code G w = code G w' → w = w'

attribute [instance] Loom.fin

theorem exists_loom : Nonempty (S.Loom b) := by
  obtain ⟨T, _, c, hc, hu⟩ := (S.reach_strandSite b false).has_code
  let := Fintype.ofFinite T
  exact ⟨⟨T, c, hc, hu _ _ _⟩⟩

namespace Loom

variable {S b} (L : S.Loom b)

/-- New arcs and hidden slots. -/
abbrev posts := (S.out.prod (Fin d')).sum (S.out.prod L.Hidden)
abbrev Post (G) := L.posts.Obj G

def addr : S.Strand G → L.Post G :=
  extend (S.exposed b) (fun u => Sum.inl (S.release b G u))
    (fun w => Sum.inr (S.strandSite b false w, L.code G w))

theorem reach_addr : S.strands.Reach L.posts (fun _ => L.addr) :=
  (S.reach_exposed b).extend (fun _ => S.exposed_injective b)
    ((Basket.reach_inl ..).comp (S.reach_release b))
    ((Basket.reach_inr ..).comp ((S.reach_strandSite b false).pair L.here))

theorem addr_exposed (u : S.pat.Kept b G) :
    L.addr (S.exposed b u) = Sum.inl (S.release b G u) :=
  (S.exposed_injective b).extend_apply ..

theorem addr_hidden {w : S.Strand G} (h : w ∉ Set.range (S.exposed b)) :
    L.addr w = Sum.inr (S.strandSite b false w, L.code G w) :=
  extend_apply' _ _ _ h

theorem addr_injective : Injective (L.addr (G := G)) := by
  intro w w' e
  by_cases h : w ∈ Set.range (S.exposed b)
  · obtain ⟨u, rfl⟩ := h
    rw [L.addr_exposed] at e
    by_cases h' : w' ∈ Set.range (S.exposed b)
    · obtain ⟨u', rfl⟩ := h'
      rw [L.addr_exposed] at e
      cases (S.release b G).injective (Sum.inl.inj e)
      rfl
    · rw [L.addr_hidden h'] at e; cases e
  · rw [L.addr_hidden h] at e
    by_cases h' : w' ∈ Set.range (S.exposed b)
    · obtain ⟨u', rfl⟩ := h'
      rw [L.addr_exposed] at e; cases e
    · rw [L.addr_hidden h'] at e
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact L.uniq h₁ h₂

theorem arc_free {a : S.NewArc G} (h : a ∉ Set.range (S.release b G)) :
    Sum.inl a ∉ Set.range L.addr := by
  rintro ⟨w, hw⟩
  by_cases e : w ∈ Set.range (S.exposed b)
  · obtain ⟨u, rfl⟩ := e
    rw [L.addr_exposed] at hw
    exact h ⟨u, Sum.inl.inj hw⟩
  · rw [L.addr_hidden e] at hw; cases hw

inductive Port where
  | out (i : Fin d')
  | inp (i : Fin d')
  | hid (i : L.Hidden)

/-- Interpretation of a port at a site. -/
def back (o : S.New G) : L.Port → L.Post G
  | .out i => Sum.inl (o, i)
  | .inp i => Sum.inl ((S.rot b G).symm (o, i))
  | .hid i => Sum.inr (o, i)

def postPort (e : L.Post G) : Bool → L.Port :=
  Sum.elim
    (fun a z => cond z (.inp (S.rot b G a).2) (.out a.2))
    (fun h _ => .hid h.2)
    e

/-- Port to use at either endpoint of a strand. -/
def port (w : S.Strand G) := L.postPort (L.addr w)

theorem back_site (w : S.Strand G) (z : Bool) :
    L.back (S.strandSite b z w) (L.port w z) = L.addr w := by
  unfold port
  by_cases h : w ∈ Set.range (S.exposed b)
  · obtain ⟨u, rfl⟩ := h
    rw [L.addr_exposed]
    cases z
    · rw [show S.strandSite b false (S.exposed b u) = _ from (S.rsrc b G u).symm]
      rfl
    · rw [show S.strandSite b true (S.exposed b u) = _ from (S.rdst b G u).symm]
      exact congrArg Sum.inl ((S.rot b G).symm_apply_apply _)
  · rw [L.addr_hidden h]
    cases z
    · rfl
    · rw [← S.site_same b w h]
      rfl

theorem here_port : S.strands.Here (fun _ => L.port) := by
  have h : L.posts.Here (fun _ => L.postPort) := by
    have ha := S.out.here_snd (Fin d')
    exact .cases
      ((ha.pair (ha.comp (S.reach_rot b))).map
        (fun x z => cond z (.inp x.2 : L.Port) (.out x.1)))
      ((S.out.here_snd L.Hidden).map (fun i (_ : Bool) => (.hid i : L.Port)))
  exact h.comp L.reach_addr

end Loom

/-! ### At the ends of each strand -/

open Basket

/-- Joint at an old terminal (outgoing `false`, incoming `true`). -/
def endJoint : G.OldArc → Bool → S.Joint G
  | a, false => (a, 0)
  | a, true => (G.oldRot.symm a, Fin.last s)

/-- Joint at a demand terminal. -/
def atJoint (e : S.pat.Dem G) (z : Bool) : S.Joint G :=
  ((S.chain G e).1, cond z (S.chain G e).2.succ (S.chain G e).2.castSucc)

theorem site_endJoint (a : G.OldArc) (z : Bool) :
    S.strandSite b z (.inl (S.endJoint a z)) = S.send b G a.1 := by
  cases z
  · exact S.first b G a
  · exact (S.last b G (G.oldRot.symm a)).trans (by rw [Equiv.apply_symm_apply])

theorem site_atJoint (e : S.pat.Dem G) (z : Bool) :
    S.strandSite b z (.inl (S.atJoint e z)) = S.place b G (S.pat.dport e z) := by
  cases z
  · exact (S.dsrc b G e).symm
  · exact (S.ddst b G e).symm

theorem reach_endJoint (z : Bool) :
    (oldArc d k).Reach S.joints (fun _ a => S.endJoint a z) := by
  cases z
  · exact (oldArc d k).reach_id.pair (Here.const _ _)
  · have h : (oldArc d k).Reach (oldArc d k) (fun G x => G.oldRot.symm x) :=
      (reach_oldRot d k).symm (A := oldArc d k) (B := oldArc d k) Base.oldRot
    exact h.pair (Here.const _ _)

theorem reach_atJoint (z : Bool) :
    S.pat.demands.Reach S.joints (fun _ e => S.atJoint e z) :=
  (((oldArc d k).reach_fst (Fin s)).pair
    (((oldArc d k).here_snd _).map (fun i => cond z i.succ i.castSucc))).comp S.reach_chain

namespace Loom

variable {S b} (L : S.Loom b)

def endPort (a : G.OldArc) (z : Bool) : L.Port :=
  L.port (.inl (S.endJoint a z)) z

def demPort (e : S.pat.Dem G) (z : Bool) : L.Port :=
  L.port (.inl (S.atJoint e z)) z

def supPort (e : S.pat.Sup G) : Bool → L.Port :=
  L.port (.inr e)

theorem back_endPort (a : G.OldArc) (z : Bool) :
    L.back (S.send b G a.1) (L.endPort a z) = L.addr (.inl (S.endJoint a z)) := by
  rw [← S.site_endJoint b a z]
  exact L.back_site ..

theorem back_demPort (e : S.pat.Dem G) (z : Bool) :
    L.back (S.place b G (S.pat.dport e z)) (L.demPort e z) =
      L.addr (.inl (S.atJoint e z)) := by
  rw [← S.site_atJoint b e z]
  exact L.back_site ..

theorem back_supPort (e : S.pat.Sup G) (z : Bool) :
    L.back (S.place b G (S.pat.sport e z)) (L.supPort e z) = L.addr (.inr e) :=
  L.back_site (.inr e) z

private theorem here_bool {A : Basket d k} {T : Type} {f : ∀ G, A.Obj G → Bool → T}
    (h : ∀ z, A.Here (fun G e => f G e z)) : A.Here f := by
  obtain ⟨r, hr⟩ := (h false).pair (h true)
  refine ⟨r, fun e => funext fun z => ?_⟩
  cases z
  · exact (Prod.mk.inj (hr e)).1
  · exact (Prod.mk.inj (hr e)).2

theorem here_endPort : (oldArc d k).Here (fun _ => L.endPort) :=
  here_bool fun z =>
    (L.here_port.comp ((S.joints.reach_inl _).comp (S.reach_endJoint z))).map (fun p => p z)

theorem here_demPort : S.pat.demands.Here (fun _ => L.demPort) :=
  here_bool fun z =>
    (L.here_port.comp ((S.joints.reach_inl _).comp (S.reach_atJoint z))).map (fun p => p z)

theorem here_supPort : S.pat.supplies.Here (fun _ => L.supPort) :=
  L.here_port.comp (S.joints.reach_inr _)

end Loom

end Shape

end OAI.Geometry.Langlands.EF.Shrink

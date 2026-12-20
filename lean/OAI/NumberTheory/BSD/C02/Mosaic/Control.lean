module

public import OAI.NumberTheory.BSD.C02.Mosaic.Projection
public import OAI.NumberTheory.BSD.C02.Win.Push

/-!
# Linearizing control

For a system of boxes with controlled moves, consider any one
of them and choose a linear representation as in `Win.Box.Linear`.
Then control by endomorphisms acts by applying rational linear
equivalences coordinatewise. To prove this we extract a linear
operation from a two-slot diagonal and use variance of a controlled
many-slot diagonal to constrain the action on arbitrary subspaces.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Win Atom

/-- Boxes on atoms with controlled moves. -/
structure Suite (F : Frame) where
  B : Atom F → Box.{1}
  linear (a) : (B a).Linear
  ctrl {a b} {I : Slots} (u : I → Move a b) : B a I ≃o B b I
  refl {a I} (p : B a I) : ctrl (fun _ => .refl a) p = p
  trans {a b c} {I : Slots} (u : I → Move a b) (v : I → Move b c) (p : B a I) :
    ctrl v (ctrl u p) = ctrl (fun i => (u i).trans (v i)) p
  perm {a b} {I J : Slots} (v : J → Move a b) (e : I ≃ J) (p : B a I) :
    ctrl v ((B a).perm I J e p) =
    (B b).perm I J e (ctrl (fun i => v (e i)) p)
  block {a b} {I J : Slots} (u : I.prod J → Move a b) (p : I → B a J) :
    ctrl u ((B a).block I J p) =
    (B b).block I J (fun i => ctrl (fun j => u (i,j)) (p i))
  mix {a b} {I : Slots} (u : Move a b) (g : I.GLQ) (p : B a I) :
    ctrl (fun _ => u) ((B a).mix I g p) = (B b).mix I g (ctrl (fun _ => u) p)

/-- View a box as a stack system. -/
abbrev stackOf (B : Box) : Stack where
  Row := B
  perm := B.perm _ _
  block := B.block _ _

def codeOf {B : Box} (r : B.Rep) : (stackOf B).Code r.V where
  enc := r.enc _
  inj := r.inj
  perm {I J} e p w := by
    change w ∈ r.enc J (B.perm I J e p) ↔ _
    rw [r.enc.map_perm,Box.mem_perm]
  block {I J} p w := by
    change w ∈ r.enc _ (B.block I J p) ↔ _
    rw [r.enc.map_block,Box.mem_block]

theorem projectOf {B : Box} (r : B.Rep) (h : B.AxisFull)
    {I J : Slots} (p : B J) (f : I → J) :
    ∃ q : B I, ∀ s, s ∈ r.enc I q ↔ ∃ t ∈ r.enc J p, ∀ i, t (f i) = s i := by
  refine ⟨B.push J I (sel f) p, fun s => ?_⟩
  simp only [r.enc_push h, Submodule.mem_map,act_sel,funext_iff]

theorem catOf (B : Box) (h : B.Linear) : (stackOf B).HasCat := by
  obtain ⟨r⟩ := h.rep
  apply (codeOf r).hasCat_of_descent
  intro M K z P hz
  let m : M := Classical.ofNonempty
  obtain ⟨q,hq⟩ := projectOf r h.full z (I:=K) (fun i => (m,i))
  refine ⟨q,fun s => (hq s).trans ?_⟩
  constructor
  · rintro ⟨t,ht,e⟩
    rw [← funext e]; exact (hz t).mp ht m
  · exact fun p => ⟨fun i => s i.2,(hz _).mpr fun _ => p,fun _ => rfl⟩

namespace Suite
variable {F : Frame} (S : Suite F) {a b : Atom F} {I : Slots}

abbrev double (I : Slots) := Slots.two.prod I
abbrev one := Slots.of Unit

def pair {α : Type*} (x y : α) : Slots.two → α
  | false => x
  | true => y

def prod (p q : S.B a I) : S.B a (double I) :=
  (S.B a).block _ _ (pair p q)

def second (g : I → Move a a) (k : double I) : Move a a :=
  pair (.refl a) (g k.2) k.1

def onRight (g : I → Move a a) : S.B a (double I) ≃o S.B a (double I) :=
  S.ctrl (second g)

theorem right_prod (g : I → Move a a) (p q : S.B a I) :
    S.onRight g (S.prod p q) = S.prod p (S.ctrl g q) := by
  rw [onRight,prod,S.block,prod]
  refine congrArg _ (funext fun i => ?_)
  cases i
  · exact S.refl _
  · rfl

def axis (a : Atom F) : S.B a (double one) := S.prod ⊥ ⊤

/-- Diagonal in two slots. -/
def diag (a : Atom F) : S.B a (double one) :=
  (S.B a).push one _ (sel Prod.snd) ⊤

def graph (g : Move a a) : S.B a (double one) :=
  S.onRight (fun _ => g) (S.diag a)

theorem graph_refl (a : Atom F) : S.graph (.refl a) = S.diag a := by
  have : second (fun _ : one => Move.refl a) = fun _ => .refl a := by
    funext ⟨i,_⟩; cases i <;> rfl
  rw [graph,onRight,this,S.refl]

variable (r : (S.B a).Rep)
local notation "l" => (false,())
local notation "r₀" => (true,())

theorem tiny_ext {α : Type*} {s t : double one → α}
    (hl : s l = t l) (hr : s r₀ = t r₀) : s = t := by
  funext ⟨i,_⟩
  cases i
  · exact hl
  · exact hr

theorem mem_prod (p q : S.B a I) (s) :
    s ∈ r.enc _ (S.prod p q) ↔
    (fun i => s (false,i)) ∈ r.enc I p ∧ (fun i => s (true,i)) ∈ r.enc I q := by
  rw [prod,r.enc.map_block,Box.mem_block]
  exact ⟨fun h => ⟨h false,h true⟩, fun h i => by cases i; exact h.1; exact h.2⟩

theorem mem_axis (s) : s ∈ r.enc _ (S.axis a) ↔ s l = 0 := by
  rw [axis,S.mem_prod,r.enc.map_bot,r.enc.map_top]
  simp [funext_iff,one]
  exact ⟨fun h => h (),fun h _ => h⟩

theorem mem_diag (s) : s ∈ r.enc _ (S.diag a) ↔ s l = s r₀ := by
  simp only [diag,r.enc_push (S.linear _).full,r.enc.map_top,Submodule.mem_map,act_sel]
  constructor
  · rintro ⟨_,_,rfl⟩; rfl
  · exact fun h => ⟨fun _ => s l,trivial,tiny_ext rfl h⟩

theorem compl_diag (a : Atom F) :
    S.diag a ⊓ S.axis a = ⊥ ∧ S.diag a ⊔ S.axis a = ⊤ := by
  obtain ⟨r⟩ := (S.linear a).rep
  constructor
  · apply r.inj
    rw [r.enc.map_inf,r.enc.map_bot]
    apply le_bot_iff.mp
    rintro s ⟨h,k⟩
    have h := (S.mem_diag ..).mp h
    have k := (S.mem_axis ..).mp k
    rw [Submodule.mem_bot]
    exact tiny_ext k (h.symm.trans k)
  · apply r.inj
    rw [r.enc.map_sup,r.enc.map_top]
    apply top_le_iff.mp
    intro s _
    let t := fun _ : double one => s l
    rw [Submodule.mem_sup]
    exact ⟨t,(S.mem_diag ..).mpr rfl,s-t,(S.mem_axis ..).mpr (sub_self _),add_sub_cancel ..⟩

theorem compl_graph (g : Move a a) :
    S.graph g ⊓ S.axis a = ⊥ ∧ S.graph g ⊔ S.axis a = ⊤ := by
  have e : S.onRight (fun _ => g) (S.axis a) = S.axis a := by
    rw [axis,S.right_prod,map_top]
  rw [graph,← e,← map_inf,← map_sup,(S.compl_diag a).1,(S.compl_diag a).2]
  exact ⟨map_bot _, map_top _⟩

def firstIso (g : Move a a) : r.enc _ (S.graph g) ≃ₗ[ℚ] r.V :=
  LinearEquiv.ofBijective
    ((LinearMap.proj l).comp (Submodule.subtype _)) (by
      constructor
      · apply (injective_iff_map_eq_zero _).mpr
        rintro ⟨s,hs⟩ h
        have k : s ∈ r.enc _ (S.graph g) ⊓ r.enc _ (S.axis a) :=
          ⟨hs,(S.mem_axis ..).mpr h⟩
        rw [← r.enc.map_inf,(S.compl_graph g).1,r.enc.map_bot,Submodule.mem_bot] at k
        exact Subtype.ext k
      · intro x
        have k : (fun _ => x) ∈ r.enc _ (S.graph g) ⊔ r.enc _ (S.axis a) := by
          rw [← r.enc.map_sup,(S.compl_graph g).2,r.enc.map_top]; trivial
        obtain ⟨s,hs,t,ht,e⟩ := Submodule.mem_sup.mp k
        have e' : s l + t l = x := congrFun e l
        rw [(S.mem_axis ..).mp ht,add_zero] at e'
        exact ⟨⟨s,hs⟩,e'⟩)

/-- Action of a move, extracted from its graph. -/
def act (g : Move a a) : r.V →ₗ[ℚ] r.V :=
  (LinearMap.proj r₀).comp ((Submodule.subtype _).comp (S.firstIso r g).symm.toLinearMap)

theorem mem_graph (g : Move a a) (s) :
    s ∈ r.enc _ (S.graph g) ↔ S.act r g (s l) = s r₀ := by
  let t := (S.firstIso r g).symm (s l)
  have hl : t.val l = s l := (S.firstIso r g).apply_symm_apply _
  change _ ↔ t.val r₀ = s r₀
  constructor
  · intro h
    have : t = ⟨s,h⟩ := (S.firstIso r g).injective hl
    rw [this]
  · intro h
    exact (tiny_ext hl h) ▸ t.property

theorem act_refl (x : r.V) : S.act r (.refl a) x = x :=
  (S.mem_graph r _ (fun _ => x)).mp (by rw [S.graph_refl,S.mem_diag])

def reshape (I : Slots) : I.prod (double one) ≃ double I where
  toFun k := (k.2.1,k.1)
  invFun k := (k.2,(k.1,()))
  left_inv _ := rfl
  right_inv _ := rfl

def graphs (g : I → Move a a) : S.B a (double I) :=
  (S.B a).perm _ _ (reshape I)
    ((S.B a).block _ _ (fun i => S.graph (g i)))

theorem mem_graphs (g : I → Move a a) (s) :
    s ∈ r.enc _ (S.graphs g) ↔ ∀ i, S.act r (g i) (s (false,i)) = s (true,i) := by
  rw [graphs,r.enc.map_perm,Box.mem_perm,r.enc.map_block,Box.mem_block]
  exact forall_congr' fun i => S.mem_graph ..

/-- Control on the second set of slots sends the diagonal to the
corresponding product of graphs, by permuting into block form. -/
theorem right_diag (g : I → Move a a) :
    S.onRight g (S.graphs (fun _ => .refl a)) = S.graphs g := by
  rw [onRight,graphs,S.perm,S.block,graphs]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  rw [S.graph_refl]
  rfl

theorem diag_inf (p : S.B a I) :
    S.graphs (fun _ => .refl a) ⊓ S.prod p ⊤ =
    S.graphs (fun _ => .refl a) ⊓ S.prod ⊤ p := by
  obtain ⟨r⟩ := (S.linear a).rep
  apply r.inj
  ext s
  simp only [r.enc.map_inf,Submodule.mem_inf,S.mem_prod,r.enc.map_top,
    S.mem_graphs,S.act_refl,Submodule.mem_top,and_true,true_and]
  exact and_congr_right fun h => by rw [funext h]

theorem graphs_inf (g : I → Move a a) (p : S.B a I) :
    S.graphs g ⊓ S.prod p ⊤ = S.graphs g ⊓ S.prod ⊤ (S.ctrl g p) := by
  have h := congrArg (S.onRight g) (S.diag_inf p)
  rwa [map_inf,map_inf,S.right_diag,S.right_prod,S.right_prod,map_top] at h

/-- The action on *all* represented subspaces is coordinatewise. -/
theorem act_mem (g : I → Move a a) (p : S.B a I) (s : I → r.V) :
    (fun i => S.act r (g i) (s i)) ∈ r.enc I (S.ctrl g p) ↔ s ∈ r.enc I p := by
  let t := fun k : double I => pair (s k.2) (S.act r (g k.2) (s k.2)) k.1
  have ht : t ∈ r.enc _ (S.graphs g) := (S.mem_graphs ..).mpr fun _ => rfl
  have e := SetLike.ext_iff.mp (congrArg (r.enc _) (S.graphs_inf g p)).symm t
  simp only [r.enc.map_inf,Submodule.mem_inf,ht,true_and,S.mem_prod,r.enc.map_top,
    Submodule.mem_top,and_true] at e
  exact e

theorem graph_trans (u v : Move a a) :
    S.onRight (fun _ => v) (S.graph u) = S.graph (u.trans v) := by
  unfold graph onRight
  rw [S.trans]
  have e : (fun k : double one =>
      (second (fun _ => u) k).trans (second (fun _ => v) k)) =
      second (fun _ => u.trans v) := by
    funext ⟨i,_⟩; cases i
    · exact Move.refl_trans _
    · rfl
  rw [e]

theorem act_trans (u v : Move a a) (x : r.V) :
    S.act r (u.trans v) x = S.act r v (S.act r u x) := by
  let t := fun k : double one => pair x (S.act r u x) k.1
  have h := (S.act_mem r (second (fun _ => v)) (S.graph u) t).mpr
    ((S.mem_graph ..).mpr rfl)
  rw [← onRight,S.graph_trans,S.mem_graph] at h
  nth_rewrite 1 [← S.act_refl r x]
  exact h


/-! ### Choosing compatible representations -/

def chosen (a : Atom F) : (S.B a).Rep := Classical.choice (S.linear a).rep

def same {a b : Atom F} (e : a = b) (u : Move a b) :
    (S.chosen a).V ≃ₗ[ℚ] (S.chosen b).V := by
  cases e
  exact {
    __ := S.act (S.chosen a) u
    toFun := S.act (S.chosen a) u
    invFun := S.act (S.chosen a) u.symm
    left_inv := fun x => by rw [← S.act_trans]; simp [S.act_refl]
    right_inv := fun x => by rw [← S.act_trans]; simp [S.act_refl]
  }

theorem same_refl (a : Atom F) :
    S.same rfl (.refl a) = LinearEquiv.refl _ _ :=
  LinearEquiv.ext (S.act_refl _)

theorem same_trans {c : Atom F} (e : a=b) (f : b=c) (u : Move a b) (v : Move b c) :
    S.same (e.trans f) (u.trans v) = (S.same e u).trans (S.same f v) := by
  cases e; cases f
  exact LinearEquiv.ext (S.act_trans _ _ _)

theorem same_mem (e : a=b) (u : I → Move a b) (p : S.B a I) (s) :
    (fun i => S.same e (u i) (s i)) ∈ (S.chosen b).enc _ (S.ctrl u p) ↔
      s ∈ (S.chosen a).enc _ p := by
  cases e
  exact S.act_mem (S.chosen a) u p s

def via (u : Move a b) : Move a.chief b.chief :=
  a.toChief.symm.trans (u.trans b.toChief)

@[implicit_reducible]
def assign : Assign F where
  V a := (S.chosen a.chief).V
  mv u := S.same u.chief (via u)
  mv_id a := by
    simp only [via,Move.refl_trans]
    rw [Move.symm_trans,S.same_refl]
  mv_trans {a b c} u v := by
    rw [← S.same_trans]
    simp [via,Move.trans_assoc]

def along (u : Move a b) : (S.B a).Hom (S.B b) where
  app _ := S.ctrl (fun _ => u)
  map_bot _ := map_bot _
  map_top _ := map_top _
  map_inf _ := map_inf _
  map_sup _ := map_sup _
  map_perm _ _ _ _ := S.perm _ _ _
  map_mix _ := S.mix _
  map_block _ _ _ := S.block _ _

@[implicit_reducible]
def rep (a : Atom F) : (S.B a).Rep :=
  (S.chosen a.chief).restrict (S.along a.toChief) (fun _ => (S.ctrl _).injective)

theorem move_mem (u : I → Move a b) (p : S.B a I) (s) :
    (fun i => S.assign.mv (u i) (s i)) ∈ (S.rep b).enc I (S.ctrl u p) ↔
      s ∈ (S.rep a).enc I p := by
  have e := (u Classical.ofNonempty).chief
  have h : S.ctrl (fun _ => b.toChief) (S.ctrl u p) =
      S.ctrl (fun i => via (u i)) (S.ctrl (fun _ => a.toChief) p) := by simp [S.trans,via]
  change _ ∈ (S.chosen b.chief).enc I (S.ctrl (fun _ => b.toChief) (S.ctrl u p)) ↔ _
  rw [h]
  exact S.same_mem e _ _ _

@[implicit_reducible]
def tiles : Tiles F where
  row a := stackOf (S.B a)
  cat a := catOf _ (S.linear a)
  ctrl u := S.ctrl u
  A := S.assign
  code a := codeOf (S.rep a)
  code_ctrl u p w := by
    have h := S.move_mem u p (fun i => (S.assign.mv (u i)).symm (w i))
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h
  code_inf := (S.rep _).enc.map_inf _
  code_sup := (S.rep _).enc.map_sup _

instance : S.tiles.Bounds where
  bounds a I := (S.B a).bounds I
  bot a I := (S.rep a).enc.map_bot I
  top a I := (S.rep a).enc.map_top I

instance : S.tiles.Mixing where
  mix {a I} := (S.B a).mix I
  enc g p := (S.rep _).enc.map_mix _ g p

instance : S.tiles.Projective where
  project f p := projectOf (S.rep _) (S.linear _).full p f

end Suite
end OAI.NumberTheory.BSD.C02.Mosaic

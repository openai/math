module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Exponent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Literal phase modulation on PMat sheaves

Exponentials on samples define actual operations and Sat compatibilities.
Also treats the degenerate case of passing an operation unchanged. No
geometry in this file.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
open _root_.CategoryTheory CategoryTheory P2 SharedCat Filter

variable {P : Probe.{0}} [P.Saturated] {W : Ban ℝ P} {I J : Type} {A : PMBase W I}
variable {b : Bool}

/-- Literal modulation of U on one sample. -/
def Pulse (A : PMBase W I) (dynamic : Bool)
    {X : A.arch.exact.Cat} (U : End X) (p : End (A.warm.obj X)) : Prop :=
  match dynamic with
  | false => p = A.warm.map U
  | true => A.Exponential U p

namespace Pulse
variable {X Y : A.arch.exact.Cat}
  {U : End X} {V : End Y} {p : End (A.warm.obj X)} {q : End (A.warm.obj Y)}

lemma unique {p'} (h : A.Pulse b U p) (g : A.Pulse b U p') : p = p' := by
  cases b with
  | false => exact h.trans g.symm
  | true => exact Exponential.unique h g

lemma square (h : A.Pulse b U p) (g : A.Pulse b V q) (f : X ⟶ Y)
    (e : U ≫ f = f ≫ V) :
    p ≫ A.warm.map f = A.warm.map f ≫ q := by
  cases b with
  | false =>
    simp only [Pulse] at h g
    rw [h,g,← Functor.map_comp,← Functor.map_comp,e]
  | true => exact Exponential.square h g f e

lemma swap {c : Bool} {V : End X} {q}
    (h : A.Pulse b U p) (g : A.Pulse c V q) (e : U ≫ V = V ≫ U) :
    p ≫ q = q ≫ p := by
  cases b with
  | false => rw [show p = _ from h]; exact (g.square g U e.symm).symm
  | true =>
    cases c with
    | false => rw [show q = _ from g]; exact h.square h V e
    | true =>
      apply Exponential.unique (Exponential.comp h g e)
      rw [add_comm]
      exact Exponential.comp g h e.symm
end Pulse

variable {L T D : Type} [Finite L] [LinearOrder L]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup D] [PartialOrder D]
  {ρ : RayData L D T}

/-- Vertical console: exact and PM layers. -/
structure Console (A : PMBase W I) (ρ : RayData L D T) where
  X : Sh L T (Obj A.arch.exact.Cat)
  Y : Sh L T (Obj A.Cat)
  txn : Txn (Obj.change A.warm) (TMap.id T) X Y
  pm : IsPMat ρ X
  pm' : IsPMat ρ Y

namespace Console
variable {c c' : Console A ρ} {d e : T} {R S : A.arch.exact.Cat}

/-- Exact operation seen on a sample. -/
def read (c : Console A ρ) (r : RepAt c.X d R) (u : c.X ⟶ c.X) : R ⟶ R :=
  r.send r ((Γmap u).app d)

/-- Via the vertical transaction. -/
abbrev atPM (c : Console A ρ) (r : RepAt c.X d R) :
    RepAt c.Y d (A.warm.obj R) := r.viaTxn c.txn

def hear (c : Console A ρ) (r : RepAt c.X d R) (p : c.Y ⟶ c.Y) :
    A.warm.obj R ⟶ A.warm.obj R :=
  (c.atPM r).send (c.atPM r) ((Γmap p).app d)

variable (c) (r : RepAt c.X d R)

lemma read_id : c.read r (𝟙 _) = 𝟙 _ := by simp [read, Γmap_id]
lemma read_zero : c.read r 0 = 0 := by simp [read, Γmap_zero]

lemma read_add (f g : c.X ⟶ c.X) :
    c.read r (f + g) = c.read r f + c.read r g := by
  simp [read, Γmap_add]

lemma read_comp (f g : c.X ⟶ c.X) :
    c.read r (f ≫ g) = c.read r f ≫ c.read r g := by
  rw [read,Γmap_comp,NatTrans.comp_app]
  exact RepBy.send_comp _ r _ _ _

lemma hear_id : c.hear r (𝟙 _) = 𝟙 _ := by simp [hear, Γmap_id]
lemma hear_zero : c.hear r 0 = 0 := by simp [hear, Γmap_zero]

lemma hear_add (f g : c.Y ⟶ c.Y) :
    c.hear r (f + g) = c.hear r f + c.hear r g := by
  simp [hear, Γmap_add]

lemma hear_comp (f g : c.Y ⟶ c.Y) :
    c.hear r (f ≫ g) = c.hear r f ≫ c.hear r g := by
  rw [hear,Γmap_comp,NatTrans.comp_app]
  exact RepBy.send_comp _ (c.atPM r) _ _ _

lemma high : ∀ᶠ d in ρ.high, ∃ R, Nonempty (RepAt c.X d R) :=
  c.pm.repr_high.mono fun _ => RepBy.exists_repBy

def Sounds (b : Bool) (u : c.X ⟶ c.X) (p : c.Y ⟶ c.Y) : Prop :=
  ∀ ⦃d R⦄ (r : RepAt c.X d R), A.Pulse b (c.read r u) (c.hear r p)

variable {c} {u : c.X ⟶ c.X} {p : c.Y ⟶ c.Y}

private lemma rise (s : RepAt c.X e S) (le : d ≤ e)
    {f : (Γ c.Y).obj d ⟶ (Γ c.Y).obj d}
    {g : (Γ c.Y).obj e ⟶ (Γ c.Y).obj e}
    (h : A.Pulse b (c.read r u) ((c.atPM r).send (c.atPM r) f))
    (k : A.Pulse b (c.read s u) ((c.atPM s).send (c.atPM s) g)) :
    f ≫ (Γ c.Y).map (homOfLE le) = (Γ c.Y).map (homOfLE le) ≫ g := by
  rw [← RepBy.send_inj (c.atPM r) (c.atPM s), RepBy.send_comp _ (c.atPM r),
    RepBy.send_comp _ (c.atPM s)]
  have a : (c.atPM r).send (c.atPM s) ((Γ c.Y).map (homOfLE le)) =
      A.warm.map (r.send s ((Γ c.X).map (homOfLE le))) :=
    c.txn.viaTxn_send c.txn r s (c.txn.naturality le)
  rw [a]
  refine h.square k _ ?_
  unfold read
  rw [← RepBy.send_comp,← RepBy.send_comp,(Γmap u).naturality]

variable [IsOrderedAddMonoid D] [IsDirectedOrder D]

open scoped Cut
lemma ext {q} (h : ∀ {d R} (r : RepAt c.X d R), c.hear r p = c.hear r q) :
    p = q := by
  apply c.pm'.toIsSheaf.ext_high c.pm'.toIsSheaf
  filter_upwards [c.high] with d ⟨_,⟨t⟩⟩
  exact (RepBy.send_inj (c.atPM t) (c.atPM t)).mp (h t)

-- As in P4.Time.Pattern, lift with zero charge.
private lemma lift {p : T → Prop} (hp : ∀ᶠ d in ρ.high, p d)
    (a : ∀ d, p d → ((Γ c.Y).obj d ⟶ (Γ c.Y).obj d))
    (n : ∀ {d e} (hd : p d) (he : p e) (g : d ≤ e),
      a _ hd ≫ (Γ c.Y).map (homOfLE g) = (Γ c.Y).map (homOfLE g) ≫ a _ he) :
    ∃ f : c.Y ⟶ c.Y, ∀ d (hd : p d), (Γmap f).app d = a d hd := by
  have h := c.pm'.toIsSheaf
  obtain ⟨f,hf⟩ := h.sat_lift_high (d := 0) h hp
    (fun d hd => a d hd ≫ (Γ c.Y).map (homOfLE (add_zero d).ge)) (by
      intro x y hx hy u
      rw [← Category.assoc,← n hx,Category.assoc,Category.assoc,
        ← (Γ c.Y).map_comp, ← (Γ c.Y).map_comp,homOfLE_comp,homOfLE_comp])
  refine ⟨f.nat,fun d hd => ?_⟩
  change f.Γ.app d d (add_zero d).le = _
  rw [← f.Γ.post (x:=d) le_rfl (homOfLE (add_zero d).le),hf d hd,Category.assoc,
    ← (Γ c.Y).map_comp]
  simp

lemma sounds (h : ∀ {d R} (r : RepAt c.X d R), ∃ p, A.Pulse b (c.read r u) p) :
    ∃ p, c.Sounds b u p := by
  let Goal {d R} (r : RepAt c.X d R) (f : (Γ c.Y).obj d ⟶ (Γ c.Y).obj d) :=
    A.Pulse b (c.read r u) ((c.atPM r).send (c.atPM r) f)
  have hr {d R} (r : RepAt c.X d R) : ∃ f, Goal r f := by
    obtain ⟨p,hp⟩ := h r
    exact ⟨(c.atPM r).back (c.atPM r) p, by simpa only [Goal,RepBy.send_back]⟩
  have hg (d) (hd : ∃ R, Nonempty (RepAt c.X d R)) :
      ∃ f, ∀ {S} (s : RepAt c.X d S), Goal s f := by
    obtain ⟨_,⟨r⟩⟩ := hd
    obtain ⟨f,hf⟩ := hr r
    refine ⟨f, fun s => ?_⟩
    obtain ⟨g,hg⟩ := hr s
    have e : f = g := by simpa using rise r s le_rfl hf hg
    rwa [e]
  choose a ha using hg
  obtain ⟨p,hp⟩ := lift c.high a (by
    rintro d e ⟨_,⟨r⟩⟩ ⟨_,⟨s⟩⟩ le
    exact rise r s le (ha _ ⟨_,⟨r⟩⟩ r) (ha _ ⟨_,⟨s⟩⟩ s))
  refine ⟨p, fun _ _ r => ?_⟩
  rw [hear,hp _ ⟨_,⟨r⟩⟩]
  exact ha _ _ r

namespace Sounds

lemma unique {p'} (h : c.Sounds b u p) (g : c.Sounds b u p') :
    p = p' :=
  ext fun r => (h r).unique (g r)

lemma swap {b' u' p'} (h : c.Sounds b u p) (g : c.Sounds b' u' p')
    (e : u ≫ u' = u' ≫ u) :
    p ≫ p' = p' ≫ p := by
  apply ext; intro _ _ r
  rw [hear_comp,hear_comp]
  apply (h r).swap (g r)
  rw [← read_comp,← read_comp,e]

omit [IsOrderedAddMonoid D] [IsDirectedOrder D] in
lemma comp {u' p'} (h : c.Sounds true u p) (g : c.Sounds true u' p')
    (e : u ≫ u' = u' ≫ u) :
    c.Sounds true (u + u') (p ≫ p') := by
  intro _ _ r
  rw [read_add, hear_comp]
  apply Exponential.comp (h r) (g r)
  rw [← read_comp,← read_comp,e]

omit [IsOrderedAddMonoid D] [IsDirectedOrder D] in
lemma origin (c : Console A ρ) : c.Sounds true 0 (𝟙 _) := by
  intro _ _ r
  rw [read_zero, hear_id]
  exact Exponential.zero ..

omit [IsOrderedAddMonoid D] [IsDirectedOrder D] in
lemma id (c : Console A ρ) : c.Sounds false (𝟙 _) (𝟙 _) := by
  intro _ _ r
  rw [read_id, hear_id]
  exact (A.warm.map_id _).symm

omit [IsOrderedAddMonoid D] [IsDirectedOrder D] in
lemma zero (c : Console A ρ) : c.Sounds false 0 0 := by
  intro _ _ r
  rw [read_zero, hear_zero]
  exact (A.warm.map_zero ..).symm

lemma sat {v q} (h : c.Sounds b u p) (k : c'.Sounds b v q)
    {f : Sat c.X c'.X d} {g : Sat c.Y c'.Y d}
    (rel : c.txn.Rel c'.txn f g) (e : f.prepend u = f.append v) :
    g.prepend p = g.append q := by
  apply Sat.ext_Γ_high c.pm'.toIsSheaf c'.pm'.toIsSheaf
  filter_upwards [c.high, (ρ.high_shift d).eventually c'.high]
    with t ⟨_,⟨r⟩⟩ ⟨_,⟨s⟩⟩
  have a :
      (c.atPM r).send (c'.atPM s) (g.Γ.app t (t+d) le_rfl) =
      A.warm.map (r.send s (f.Γ.app t (t+d) le_rfl)) :=
    c.txn.viaTxn_send c'.txn r s (rel.comm t _ le_rfl)
  rw [Sat.Γ_prepend,Sat.Γ_append,Sat.prepend_app,Sat.append_app,
    ← RepBy.send_inj (c.atPM r) (c'.atPM s), RepBy.send_comp _ (c.atPM r),
    RepBy.send_comp _ (c'.atPM s),a]
  apply (h r).square (k s)
  rw [read,read, ← RepBy.send_comp, ← RepBy.send_comp,
    ← Sat.prepend_app, ← Sat.append_app, ← Sat.Γ_prepend, ← Sat.Γ_append,e]

variable {L' T' D' : Type} [Finite L'] [LinearOrder L']
  [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  [AddCommGroup D'] [PartialOrder D'] [IsOrderedAddMonoid D'] [IsDirectedOrder D']
  {σ : RayData L' D' T'}
  {B : PMBase W J}
  {F : A.arch.exact.Cat ⥤ B.arch.exact.Cat} {G : A.Cat ⥤ B.Cat}
  [F.Additive] [G.Additive]
  {m : Console B σ}

omit [F.Additive] [G.Additive] in
private lemma pulse_map (e : A.warm ⋙ G ≅ F ⋙ B.warm)
    (pre : PreservesExp F G e.symm.app)
    {R : A.arch.exact.Cat} {U : End R} {p}
    (h : A.Pulse b U p) :
    B.Pulse b (F.map U) ((e.app R).inv ≫ G.map p ≫ (e.app R).hom) := by
  cases b with
  | true => exact pre h
  | false =>
    change p = A.warm.map U at h
    rw [h]
    exact ((e.app R).inv_comp_eq.mpr (e.hom.naturality U))

omit [IsOrderedAddMonoid D] [IsDirectedOrder D] [IsOrderedAddMonoid D'] [IsDirectedOrder D'] in
private lemma rep_comm {A B : Type*} [Category.{0} A] [Category.{0} B]
    [Preadditive A] [Preadditive B] {X : Sh L T (Obj A)} {Y : Sh L' T' (Obj B)}
    {F : A ⥤ B} [F.Additive] {τ : TMap T T'} (k : Txn (Obj.change F) τ X Y)
    {R S} (r : RepAt X d R) (s : RepAt Y (τ d) S) {p q}
    (e : F.map (r.send r p) ≫ (k.repIso r s).hom =
      (k.repIso r s).hom ≫ s.send s q) :
    (Obj.change F).map p ≫ (k.app d).hom = (k.app d).hom ≫ q := by
  rw [← RepBy.send_inj (r.change F) s,
    RepBy.send_comp _ (r.change F),RepBy.send_comp _ s,RepBy.change_send]
  exact e

lemma transmit {τ : TMap T T'} {v q}
    (h : c.Sounds b u p) (g : m.Sounds b v q)
    (rays : τ.Rays ρ σ)
    {f : Txn (Obj.change F) τ c.X m.X} {k : Txn (Obj.change G) τ c.Y m.Y}
    (e : A.warm ⋙ G ≅ F ⋙ B.warm)
    (pre : PreservesExp F G e.symm.app)
    (sq : ∀ {d R S} (r : RepAt c.X d R) (s : RepAt m.X (τ d) S),
      k.repIso (c.atPM r) (m.atPM s) = e.app R ≪≫ B.warm.mapIso (f.repIso r s))
    (rel : f.NatRel f u v) :
    k.NatRel k p q := by
  apply Txn.natRel_high rays m.pm'.toIsWeak
  filter_upwards [c.high] with d ⟨R,⟨r⟩⟩
  obtain ⟨s,u',i⟩ : ∃ s : RepAt m.X (τ d) (F.obj R),
      m.read s v = F.map (c.read r u) ∧ f.repIso r s = Iso.refl _ :=
    ⟨_, f.viaTxn_send f r r (rel d), f.repIso_viaTxn r⟩
  have p' := pulse_map e pre (h r)
  rw [← u'] at p'
  have eq := p'.unique (g s)
  have e' := sq r s
  erw [i,B.warm.mapIso_refl,Iso.trans_refl] at e'
  apply rep_comm k (c.atPM r) (m.atPM s)
  rewrite [e']
  exact (e.app R).inv_comp_eq.mp eq

end Sounds
end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase

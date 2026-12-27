module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Ballast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Lane.Splice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Patch lifts

Section transfer candidates from the pattern with late tail.
Work at arbitrary precision. Given teeth cash to lift off the total pattern
at y, pay the x price and any fixed positive y fee. Refund whichever of
the fees is on the marked axis; retain the exact prescription of the lift
on each marked piece of the pattern (i.e. on the joint slot).
Then in the outgoing case compare candidates and take a filter.
-/

section
variable {I T A : Type*} [Finite I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {d e : T}

lemma unit_step {X : Sh I T A} {p : Cut T} (u : UnitCut X p)
    (t : d ⟶ e) (l : d + p.val = e) : IsIso ((Γ X).map t) := by
  have := u.map_iso t l
  exact inferInstanceAs (IsIso ((sections I A).map _))

variable {X Y : Deck T (Chart I ⥤ A)}
    {ps rs : List (Cut T)} {p r : Cut T}

/-- Figure out what the lifted and refunded section does on further slots. -/
lemma hoist (w : Sat (X.slot ps) (Y.slot ps) p.val)
    (de : d ≤ e) (ep : e ≤ d+p.val) (pe : e+r.val = d+p.val)
    (u : UnitCut (Y.slot rs) r)
    (iso : IsIso (send (Y.drop (Press.nil (ps:=ps))) (d+p.val))) :
    ∃ f : (Γ (X.slot [])).obj d ⟶ (Γ (Y.slot rs)).obj e,
      ∀ {qs} (a : Press rs qs) (b : Press ps qs) (g : X.slot qs ⟶ Y.slot qs),
        dip b w = pay p g →
          f ≫ send (Y.drop a) e = send (X.drop .nil ≫ g) d ≫ (Γ _).map (homOfLE de) := by
  let d' := d+p.val
  let g := send (X.drop .nil) d ≫ w.Γ.app d d' le_rfl ≫
    inv (send (Y.drop .nil) d') ≫ send (Y.drop (Press.nil (ps:=rs))) d'
  have := unit_step u (homOfLE ep) pe
  refine ⟨g ≫ inv ((Γ _).map (homOfLE ep)), ?_⟩
  intro qs a b h v
  have t : UnitCut (Y.slot qs) r :=
    pass_unit u (fun q hq => by
      obtain ⟨_,l,m⟩ := a q hq
      exact (Y.killed l).mono m)
  have := unit_step t (homOfLE ep) pe
  rw [← cancel_mono ((Γ _).map (homOfLE ep)),Category.assoc, ← send_naturality,
    Category.assoc, IsIso.inv_hom_id_assoc]
  unfold g
  simp only [Category.assoc, ← Functor.map_comp]
  rw [send_comp,Y.chain,← Y.chain Press.nil b, ← send_comp,IsIso.inv_hom_id_assoc,
    ← send_append,dip_append,v, send_prepend,send_pay,
    send_comp_assoc,X.chain,send_comp_assoc]
  rfl

end

open scoped NNReal
namespace Voyage

variable {C : Context} {W : WX C} {v : Voyage W} {a b b' : Tide W.b.u}
    {z : Cut W.T} {F : v.Focus z}
    {d d' : W.T} {c : Comb W.b.u} {ε : ℝ≥0}

abbrev source (v : Voyage W) (a) := (sky W (v.X a)).slot []
abbrev target (v : Voyage W) (b) := (sky W (v.Y b)).slot v.rim
abbrev portY (v : Voyage W) (z b) := (sky W (v.Y b)).slot (v.joint z)
abbrev visit (v : Voyage W) (z b) : v.target b ⟶ v.portY z b :=
  (sky W _).drop .more

abbrev Focus.Good.want (h : F.Good a b) : v.source a ⟶ v.portY z b :=
  (sky W _).drop .nil ≫ h.signal

abbrev RX (v : Voyage W) (a b N) (d d' : W.T) :=
  (Γ ((sea W N (v.X a)).slot [])).obj d ⟶
    (Γ ((sea W N (v.Y b)).slot v.rim)).obj d'

def Follows {N} (l : d ≤ d') (f : v.RX a b N d d') (h : F.Good a b) : Prop :=
  f ≫ send (dusk N (v.visit z b)) d' =
    send (dusk N h.want) d ≫ (Γ _).map (homOfLE l)

def Teeth {N} (l : d ≤ d') (f : v.RX a b N d d') (c : Comb W.b.u) : Prop :=
  ∀ j, ∀ h : Piece a b (c.edge j), Follows (F:=v.focus h.short) l f h

abbrev yfee (v : Voyage W) (ε : ℝ≥0) := sunray v.y (flatCost _ ε)
abbrev xfee (v : Voyage W) (c : Comb W.b.u) (b N) := sunray v.x (c.price b N)
abbrev total (v : Voyage W) (ε : ℝ≥0) (c b N) := v.xfee c b N + v.yfee ε

private lemma launch (N : Amount W.b.u) {p}
    (hc : c.Invites a b p) (pos : 0 < ε)
    (cash : v.need b (d + (v.yfee ε).val) ≤ c.cash)
    (r : Amount W.b.u) (l : d ≤ d')
    (e : d' + (sunray v.root r).val = d + (v.total ε c b N).val) :
    ∀ᶠ k in atTop, ∃ f : v.RX a b N.val d d',
      ∀ j {z} (F : v.Focus z), F.p = c.collection p k j →
        ∀ h : F.Good a b, Follows l f h := by
  have room : v.need b (d + (v.total ε c b N).val) ≤ c.cash := by
    change v.need b (d + ((v.xfee c b N).val + (v.yfee ε).val)) ≤ _
    rw [← add_assoc,add_right_comm]
    exact (v.need_add_x ..).le.trans cash
  filter_upwards [hc.tail N pos, afloat room p N.val] with k tail iso
  obtain ⟨w,splice⟩ := v.patch tail.pattern v.valid
    (sunpin (c.price b N)) (sunpin (flatCost _ ε)) (fun _ => le_rfl) (fun _ => le_rfl)
  have ep := (le_add_of_nonneg_right (sunray v.root r).property).trans e.le
  obtain ⟨f,hf⟩ := hoist (p:=v.total ε c b N) w l ep e
    (unit_sea _ (v.unit (v.okY b) (white_sunpin r))) iso
  refine ⟨f,?_⟩
  rintro j z ⟨p,short,cut⟩ rfl h
  rw [Follows,Focus.Good.want, ← dusk_comp,dusk_drop]
  apply hf .more ((v.thinTo (tail.pattern.le_total j)).trans
    (Focus.joint_head ⟨_,short,cut⟩))
  exact (dip_dip ..).symm.trans (h.spliced (splice j))

lemma le_y (v : Voyage W) (d : W.T) (ε) : d ≤ d + (v.yfee ε).val :=
  le_add_of_nonneg_right (v.yfee ε).property

lemma le_x (v : Voyage W) (d : W.T) (c b N) : d ≤ d + (v.xfee c b N).val :=
  le_add_of_nonneg_right (v.xfee c b N).property

lemma Out.choose (o : v.Out) (N : Amount W.b.u)
    (hc : c.Invites a b F.p) (pos : 0 < ε)
    (cash : v.need b (d + (v.yfee ε).val) ≤ c.cash) :
    ∃ f : v.RX a b N.val d _, Teeth (v.le_y d ε) f c ∧
      ∀ h : F.Good a b, Follows (v.le_y d ε) f h := by
  have cost : d + (v.yfee ε).val + (sunray v.root (c.price b N)).val =
      d + (v.total ε c b N).val := by rw [o,add_right_comm,add_assoc]; rfl
  obtain ⟨_,f,t⟩ := (launch N hc pos cash _ (v.le_y d ε) cost).exists
  exact ⟨f,fun j h => t (some (some j)) _ rfl h, t (some none) F rfl⟩

lemma return_buoy (r : v.root = v.y)
    (N : Amount W.b.u) (hc : c.Usable a b)
    (cash : v.need b (d + (v.yfee 1).val) ≤ c.cash) :
    ∀ᶠ k in atTop, ∃ f : v.RX a b N.val d _,
      ∀ h : (v.focus (buoy_short k)).Good a b, Follows (v.le_x d c b N) f h := by
  have cost : d + (v.xfee c b N).val + (sunray v.root (flatCost _ 1)).val =
      d + (v.total 1 c b N).val := by rw [r,add_assoc]; rfl
  filter_upwards [launch N hc.empty zero_lt_one cash _ (v.le_x d c b N) cost]
    with k ⟨f,t⟩
  exact ⟨f,t none _ rfl⟩

variable {N : W.α → ℝ} {l : d ≤ d'} {f g : v.RX a b N d d'}

lemma Out.unique (o : v.Out) (hc : c.Usable a b)
    (cash : v.need b d' ≤ c.cash)
    (hf : Teeth l f c) (hg : Teeth l g c) :
    f = g :=
  o.sees_sea N hc cash f g (fun j => (hf j (hc.piece j)).trans (hg j _).symm)

/-! ### Comparing with later requests -/

abbrev liftTo (f : v.RX a b N d d') (b' : Tide W.b.u) : v.RX a b' N d d' :=
  f ≫ send (dusk N (v.rise v.y b b' v.rim)) d'

lemma Focus.Good.want_arrive (h : F.Good a b) (k : b ≤ b') (h' : F.Good a b') :
    h.want ≫ v.rise v.y b b' (v.joint z) = h'.want := by
  rw [want,want,Category.assoc,h.arrive k h']

lemma Follows.arrive {h : F.Good a b} (hf : Follows l f h)
    (k : b ≤ b') (h' : F.Good a b') :
    Follows l (liftTo f b') h' := by
  rw [Follows,liftTo,Category.assoc,send_comp,dusk_comp,
    visit,v.rise_drop, ← dusk_comp, ← send_comp, ← Category.assoc]
  rw [show (sky W _).drop _ = v.visit z b from rfl,hf,Category.assoc,
    send_naturality,send_comp_assoc,dusk_comp,h.want_arrive k h']

lemma Teeth.arrive (hf : Teeth l f c) (hc : c.Usable a b) (k : b ≤ b') :
    Teeth l (liftTo f b') c :=
  fun j h => (hf j (hc.piece j)).arrive k h

/-- The comb filter: unboundedly many teeth, starting arbitrarily late.
Keep the log height fixed. -/
def stream (b : Tide W.b.u) : Filter (Comb W.b.u) :=
  map (fun t : ℕ × Tide W.b.u => ⟨b,t.1,t.2⟩) (atTop ×ˢ atTop)

instance (b : Tide W.b.u) : (stream b).NeBot :=
  Filter.NeBot.map inferInstance _

lemma stream_invites (k : b ≤ b') {p : Edge W.b.u} (h : Piece a b' p) :
    ∀ᶠ c in stream b, c.Invites a b' p :=
  eventually_map.mpr ((tendsto_snd.eventually (Comb.eventually_invites h)).mono
    (fun _ t => t _ k le_rfl))

abbrev Affordable (v : Voyage W) (b : Tide W.b.u) (d : W.T) (b' : Tide W.b.u) :=
  ∀ᶠ c in stream b, v.need b' d ≤ c.cash

lemma affordable_of (h : ∃ K, ∀ i, v.need b' d i ≤ K * exp (b i)) :
    v.Affordable b d b' := by
  obtain ⟨K,h⟩ := h
  refine eventually_map.mpr ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop ⌈K / 0.006⌉₊)]
    with t ht i
  exact (h i).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by norm_num)).mp (Nat.ceil_le.mp ht)) (exp_nonneg _))

/-- A filter of section maps eventually passing each test in the
affordable range. After spotting we will have affordability
for all requested cutoffs. -/
lemma Out.floats (o : v.Out) (a) (N : Amount W.b.u) (pos : 0 < ε)
    (budget : v.Affordable b (d + (v.yfee ε).val) b) :
    ∃ L : Filter (v.RX a b N.val d (d + (v.yfee ε).val)), L.NeBot ∧
      ∀ {b'}, b ≤ b' → v.Affordable b (d + (v.yfee ε).val) b' →
        ∀ {z} {F : v.Focus z} (h : F.Good a b'),
          ∀ᶠ f in L, Follows (v.le_y d ε) (liftTo f b') h := by
  have build (c : Comb W.b.u) (u : c.Usable a b)
      (cash : v.need b (d + (v.yfee ε).val) ≤ c.cash) :
      ∃ f : v.RX a b N.val d _, Teeth (v.le_y d ε) f c :=
    let ⟨f,t,_⟩ := o.choose (F:=v.focus (zero_piece a b).short) N u.empty pos cash
    ⟨f,t⟩
  choose! f t using build
  refine ⟨(stream b).map f,inferInstance, ?_⟩
  intro b' k budget' z F h
  refine eventually_map.mpr ?_
  filter_upwards [budget,budget',stream_invites le_rfl (zero_piece a b),stream_invites k h]
    with c cash cash' u u'
  obtain ⟨g,t',e⟩ := o.choose (F:=F) N u' pos cash'
  rw [o.unique u'.usable cash' ((t c u.usable cash).arrive u.usable k) t']
  exact e h

end Voyage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

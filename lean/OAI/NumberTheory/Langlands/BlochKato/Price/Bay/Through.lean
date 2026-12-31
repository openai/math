module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Plain

/-!
# Erasing a break and passing through it
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}
variable {p q r p' q' r' : D.C}

/-- Erase by projection on both legs to tensor unit and composition.
In untyped notation the projection inserts an e-wire between pieces. -/
def erase₀ (a : Atom M) : M.V :=
  M.act (a.y.val * A.t A.e (peb a.r)) a.x.val

lemma erase_rules : Rules (erase₀ (M:=M)) where
  fst := by intros; simp [erase₀]
  snd := by intros; simp [erase₀,add_mul,smul_mul_assoc]
  slide := by
    intro p q r p' q' r' i j k hi hj x y
    simp only [erase₀,post_val,pre_val,D.map,M.law]
    rw [hi,hj,mul_assoc,mul_assoc,A.tt,A.tt,peb_l,peb_r]
    calc
      _ = M.act (y.val * A.t (peb q' * A.e * peb p) (D.val k)) x.val := by
        conv_lhs => rw [← fixed x,M.law,mul_assoc,peb_t,A.tt,peb_r]
      _ = _ := by
        conv_rhs => rw [← starts y,mul_assoc,peb_t,A.tt,peb_l]
        rw [mul_assoc (peb _) A.e]

def erase : Break M →ₗ[O] M.V := lift erase₀ erase_rules

lemma erase_box (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    erase (box x y) = M.act (y.val * A.t A.e (peb r)) x.val := by
  rw [erase,lift_box]; rfl

lemma erase_join (he : peb q = A.e) (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    erase (box x y) = M.act y.val x.val := by
  rw [erase_box,← he,← peb_t,starts]

lemma erase_finish (a : A.R) (z : Break M) :
    erase (finish a z) = M.act a (erase z) := by
  refine atom z ?_
  intros
  rw [finish_box,erase_box,erase_box,after_val,M.law,mul_assoc]

lemma erase_far (f : Away M) (z : Break M) :
    erase (far f z) = f.val (erase z) := by
  refine atom z ?_
  intros
  rw [far_box,erase_box,erase_box,near_val,away_act]

/-- The through corner of the coend. -/
def channel (z : Break M) : Prop := plug (twin D A.e A.e) z = z

lemma channel_iff (z : Break M) :
    channel z ↔ Shape z (tUnit D.C) (tUnit D.C) := by
  rw [channel,← D.unit]
  exact ⟨fun h => by rw [← h]; exact shape_plug .., plug_fix⟩

lemma channel_box (hp : peb p = A.e) (hq : peb q = A.e)
    (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    channel (box x y) := by
  have e := plug_fix (show Shape (box x y) p q from ⟨_,_,_,rfl⟩)
  rwa [hp,hq] at e

lemma channel_null {z : Break M} (hz : channel z) (he : erase z = 0) : z = 0 := by
  obtain ⟨r,x,y,rfl⟩ := (channel_iff z).mp hz
  obtain ⟨s,hs,_⟩ := D.units y.val
  obtain ⟨m,hm⟩ := D.full hs (starts y)
  let k : Mor r s := (tLUnit r).inv ≫ₐ m
  let f := tUnit D.C ◁ₐ k
  have mk : f ≫ₐ (tLUnit s).hom = m := by
    unfold f
    rw [tLUnit_nat]
    exact (tLUnit r).hom_inv_seq m
  have km : m ≫ₐ (tLUnit s).inv = f := by rw [← mk]; simp
  rw [erase_join D.unit] at he
  have null : post f x = 0 := Subtype.ext (by
    rw [post_val,← km,D.seq,hm,← M.law,he,map_zero]
    rfl)
  have ey : y = pre f (toIn (tLUnit s).hom) :=
    Subtype.ext (by
      rw [pre_val]
      exact hm.symm.trans ((congrArg _ mk.symm).trans (D.seq ..)))
  rw [ey, slide (enter (tUnit D.C)) (exit (tUnit D.C)) k, null]
  simp

lemma channel_eq {z w : Break M} (h : channel z) (j : channel w)
    (e : erase z = erase w) : z = w :=
  sub_eq_zero.mp (channel_null (z:=z-w)
    (by rw [channel,map_sub,h,j]) (by rw [map_sub,e,sub_self]))

lemma channel_exists (x : M.V) : ∃ z, channel z ∧ erase z = x := by
  refine ending x (fun p u => ?_)
  refine ⟨_,channel_box D.unit D.unit (post (tLUnit p).inv u) (toIn (tLUnit p).hom),?_⟩
  rw [erase_join D.unit]
  change M.act (D.val (tLUnit p).hom) _ = _
  rw [post_val,M.law,← D.seq,IsoA.inv_hom]
  exact fixed u

def send : M.V →ₗ[O] Break M :=
  byAxpy (fun x => (channel_exists x).choose) (by
    intro c x y
    refine channel_eq (channel_exists _).choose_spec.1 ?_ ?_
    · rw [channel,map_add,map_smul,(channel_exists x).choose_spec.1,(channel_exists y).choose_spec.1]
    · rw [(channel_exists _).choose_spec.2,map_add,map_smul,
        (channel_exists x).choose_spec.2,(channel_exists y).choose_spec.2])

lemma erase_send (x : M.V) : erase (send x) = x := (channel_exists x).choose_spec.2
lemma channel_send (x : M.V) : channel (send x) := (channel_exists x).choose_spec.1

lemma eq_send {z : Break M} {x : M.V} (h : channel z) (e : erase z = x) : z = send x :=
  channel_eq h (channel_send _) (e.trans (erase_send x).symm)

lemma finish_send (a : A.R) (x : M.V) :
    finish a (send x) = send (M.act a x) :=
  eq_send (by rw [channel,← finish_plug,channel_send]) (by rw [erase_finish,erase_send])

lemma far_send (f : Away M) (x : M.V) :
    far f (send x) = send (f.val x) :=
  eq_send (by rw [channel,← far_plug,channel_send]) (by rw [erase_far,erase_send])

lemma weave_channel {z w : Break M} (h : channel z) (j : channel w) :
    weave z w = send (M.t (erase z) (erase w)) := by
  obtain ⟨r,x,y,rfl⟩ := (channel_iff z).mp h
  obtain ⟨s,u,v,rfl⟩ := (channel_iff w).mp j
  have ee : peb (tUnit D.C ⊗ₒ tUnit D.C) = A.e := by rw [peb_t,peb,D.unit,A.te]
  rw [weave_box,erase_join D.unit,erase_join D.unit]
  apply eq_send (channel_box ee ee ..)
  rw [erase_join ee,pre_val,post_val,M.law,mul_assoc,← D.seq,IsoA.hom_inv]
  rw [show D.val (aid _) = peb _ from rfl,starts,pair_val,side_val,M.nat]

lemma weave_send (x y : M.V) :
    weave (send x) (send y) = send (M.t x y) := by
  rw [weave_channel (channel_send x) (channel_send y),erase_send,erase_send]

lemma plain_send {x : M.V} (h : M.act A.e x = x) : plain M x A.e = send x := by
  let i := tUnit D.C
  let u : Out M i := ⟨x,show M.act (D.val (aid (tUnit D.C))) x = x by rwa [D.unit]⟩
  let v : In i := ⟨A.e, show _ * peb (tUnit D.C) = _ by rw [peb,D.unit,A.idem A.obj_e]⟩
  change plain M u.val v.val = send u.val
  rw [plain_flat,flat,LinearMap.compl₁₂_apply]
  apply eq_send (channel_box D.unit D.unit ..)
  rw [erase_join D.unit,pre_val,post_val,M.law,mul_assoc,← D.seq,IsoA.inv_hom]
  exact (congrArg (fun t => M.act t u.val) (starts v)).trans h

/-- Contract optic from a given arrow. It ends at the two unit legs. -/
def cap (D : Deck A) (f : A.R) : Opt D := send (M:=reg D) f

lemma cap_left (D : Deck A) (f) :
    plug (twin D A.e A.e) (cap D f) = cap D f :=
  channel_send _

lemma cap_right (D : Deck A) (f a b) :
    plug (cap D f) (twin D a b) = cap D (b*f*a) := by
  rw [plug_twin_far,cap,finish_send,far_send]
  rfl

lemma plug_channel_plain {o : Opt D} (h : channel o) (x : M.V) (y : A.R) :
    plug o (plain M x y) = send (M.act (y * (erase (M:=reg D) o : A.R)) x) := by
  obtain ⟨r,u,v,rfl⟩ := (channel_iff o).mp h
  refine ending x (fun p k => starting D y (fun q w => ?_))
  rw [plain_flat,plug_box_flat,erase_join D.unit]
  apply eq_send (channel_box D.unit D.unit ..)
  rw [erase_join D.unit,pre_val,peek_val,post_val,see_val]
  change _ = M.act (w.val * (v.val * raw u)) k.val
  rw [← mul_assoc,starts,← M.law _ (peb p),fixed,M.law,mul_assoc]

lemma plug_cap_plain (f : A.R) (x : M.V) (y : A.R) :
    plug (cap D f) (plain M x y) = send (M.act (y*f) x) := by
  rw [cap,plug_channel_plain (channel_send _),erase_send]

/-- Cap for identifications: its source object is incoming p tensored
with outgoing p, so inserts the appropriate unitors. -/
def close (D : Deck A) (p : A.R) := cap D (A.Linv p * A.Rho p)

lemma close_left (D : Deck A) (p) :
    plug (twin D A.e A.e) (close D p) = close D p :=
  cap_left ..

lemma close_right (D : Deck A) {p} (hp : A.Obj p) :
    plug (close D p) (weave (twin D p A.e) (twin D A.e p)) = close D p := by
  rw [twin_weave,close,cap_right,
    ← mul_assoc (A.t A.e p),A.left.gl,A.idem hp,mul_assoc,A.right.fr,A.idem hp]

lemma plug_close {p} (hp : A.Obj p) (x : M.V) :
    finish (A.L p) (plug (close D p)
      (weave (plain M x A.e) (plain M M.u p))) =
      send (M.act (A.Rho p) (M.t x M.u)) := by
  rw [weave_plain, close, plug_cap_plain, finish_send, M.law,
    ← mul_assoc,A.left.fr,A.idem hp,← mul_assoc,A.left.fg,A.idem hp]
  change send (M.act (p * A.Rho p) _) = _
  rw [show p * A.Rho p = A.Rho (p*p) from A.right.fl ..,A.idem hp]

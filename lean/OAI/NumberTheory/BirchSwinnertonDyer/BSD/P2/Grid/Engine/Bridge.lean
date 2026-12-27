module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Band

/-!
# Transport and reflection of local scores

A map shifting markers and depth, intertwining U and E, transports
local scores. This uses the finite mesh. A family with marker shift
zero that jointly reflects depth jointly reflects local scores.

Applications include integral scalar shifts; passage to all
prolongations over a larger field; the maps of the operator systems
(intertwining all T). We also treat product maps, for which we
need a bounded (finite representative) variant of the mesh.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

section
variable (G' : Engine pens Y)
  [SubobjectComplete C]
  {F F' : Level} (L : Site F pens) (L' : Site F' pens)

structure Bridge (f : X ⟶ Y) (c : K → ℚ) (z : ℝ) : Prop where
  depth (a x) : push f (G.D L.S a x) ≤ G'.D L'.S (a+c) (x+z)
  moveU (k) {d} : 0 ≤ d → ∀ R,
    push f ((G.U L k d).act R) = (G'.U L' k d).act (push f R)
  moveE (k) {d} : 0 ≤ d → ∀ R,
    push f ((G.E L k d).act R) = (G'.E L' k d).act (push f R)

variable {G G' L L'} {f : X ⟶ Y} {a b c : K → ℚ} {x y z : ℝ} (β : Tilt K)
  {R : Subobject X}

namespace Bridge

lemma move (h : G.Bridge G' L L' f c z) (hb : 0 ≤ b) (R) :
    push f ((G.Us L b).act R) = (G'.Us L' b).act (push f R) := by
  classical
  rw [Us,Us]
  generalize (Finset.univ : Finset K) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih =>
    rw [Finset.prod_insert ne,Finset.prod_insert ne,Op.mul_act,Op.mul_act,
      h.moveU i (hb i),ih]

variable [SubobjectUpper C] [DecidableEq K]

lemma map (h : G.Bridge G' L L' f c z) (a x) :
    push f (G.band L β a x) ≤ G'.band L' β (a+c) (x+z) := by
  refine G'.band_left L' β fun t ht ↦ ?_
  rw [push_le_iff_le_pull]
  refine G.mesh_le L β (sub_lt_iff_lt_add.mpr ht) fun b hb ↦ ?_
  rw [← push_le_iff_le_pull,gen,h.move hb]
  refine le_trans (b := G'.gen L' β (a+c) t b) (Op.mono _ ?_) (G'.gen_band _ _ hb)
  simpa [sub_add_eq_add_sub] using h.depth (a-b) (t-z-β.cap b)

lemma reflects_family {ι : Type*} {L' : ι → Site F' pens}
    (h : ∀ i, G.Bridge G' L (L' i) f 0 z)
    (reflect : ∀ a x, G.D L.S a 0 ⊓ pull f (⨅ i, G'.D (L' i).S a (x+z)) ≤ G.D L.S a x)
    (a x) :
    G.D L.S a 0 ⊓ pull f (⨅ i, G'.band (L' i) β a (x+z)) ≤ G.band L β a x := by
  let P a x := G.D L.S a 0 ⊓ pull f (⨅ i, G'.band (L' i) β a (x+z))
  have le (i a x) : push f (P a x) ≤ G'.band (L' i) β a (x+z) :=
    push_le_iff_le_pull.mpr (inf_le_right.trans (pull_mono _ (iInf_le _ i)))
  have depth0 (i a) : push f (G.D L.S a 0) ≤ G'.D (L' i).S a 0 := by
    simpa using ((h i).depth a 0).trans G'.D_bot₀
  refine (show G.Checked L β P from ?_).le a x
  constructor
  · refine fun a x ↦ le_inf G.D_bot₀ (push_le_iff_le_pull.mp (le_iInf fun i ↦ ?_))
    exact (by simpa using (h i).depth a x : push f _ ≤ G'.D (L' i).S a (x+z)).trans
      (G'.D_band _ β ..)
  · refine fun a x ↦ le_trans (le_inf inf_le_left (push_le_iff_le_pull.mp
      (le_iInf fun i ↦ ?_))) (reflect _ _)
    rw [sub_add_eq_add_sub]
    exact (le i a x).trans (G'.band_D _ β ..)
  · refine fun {a k d e} p x ↦ le_inf inf_le_left (push_le_iff_le_pull.mp (le_iInf fun i ↦ ?_))
    rw [sub_add_eq_add_sub]
    refine le_trans (le_inf ((push_mono _ inf_le_left).trans (depth0 i _)) ?_)
      ((G'.checked (L' i) β).right p (x+z))
    rw [← push_le_iff_le_pull, ← Op.act, ← (h i).moveU k p.hd]
    refine le_trans (push_mono _ (push_le_iff_le_pull.mpr inf_le_right)) ?_
    rw [push_sup,(h i).moveE k p.he]
    exact sup_le_sup (le i a x) (Op.mono _ (depth0 i _))
  · refine fun {a k d e} p x ↦ le_inf inf_le_left (push_le_iff_le_pull.mp (le_iInf fun i ↦ ?_))
    refine le_trans (le_inf ((push_mono _ inf_le_left).trans (depth0 i _)) ?_)
      ((G'.checked (L' i) β).left p (x+z))
    rw [← push_le_iff_le_pull, ← Op.act, ← (h i).moveE k p.he]
    refine le_trans (push_mono _ (push_le_iff_le_pull.mpr inf_le_right)) ?_
    rw [push_sup,(h i).moveU k p.hd]
    exact sup_le_sup (le i a x) (Op.mono _ (depth0 i _))

lemma reflects (h : G.Bridge G' L L' f 0 z)
    (reflect : ∀ a x, G.D L.S a 0 ⊓ pull f (G'.D L'.S a (x+z)) ≤ G.D L.S a x)
    (a x) :
    G.D L.S a 0 ⊓ pull f (G'.band L' β a (x+z)) ≤ G.band L β a x := by
  simpa using reflects_family β (fun _ : Unit ↦ h)
    (fun a x ↦ by simpa using reflect a x) a x

end Bridge

lemma bridge_shift {g : G.Op} (h : G.Shift L.S g b z) :
    G.Bridge G L L g.arr b z where
  depth := h
  moveU _ _ _ R := g.comm _ R
  moveE _ _ _ R := g.comm _ R

/-! ## Arrows -/

variable (G G')

/-- A morphism of operator systems at given bound. -/
structure Link (g : X ⟶ Y) (q : Pole) (c : K → ℚ) : Prop where
  wire (p a) : push g (G.W p a) ≤ G'.W (p+q) (a+c)
  comm {a s r} : Valid a s → 0 ≤ r →
    (G.T s r).arr ≫ g = g ≫ (G'.T s r).arr

variable {G G'} {q : Pole}

lemma Link.bridge (h : G.Link G' f q c) (t : L.S.Touch q z) :
    G.Bridge G' L L f c z where
  depth a x := by
    rw [push_le_iff_le_pull]
    exact G.D_le fun p hp ↦ push_le_iff_le_pull.mp
      ((h.wire p a).trans (G'.W_le_D (hp.add t)))
  moveU k _ hd R := by
    classical
    rw [Op.act,Op.act,U,U,← push_comp,h.comm (L.valid_u k)
      (div_nonneg hd (L.span_pos _).le),push_comp]
  moveE k _ hd R := by
    classical
    rw [Op.act,Op.act,E,E,← push_comp,h.comm (L.valid_e k)
      (div_nonneg hd (L.span_pos _).le),push_comp]

omit [SubobjectComplete C] in
def Faithful (G : Engine pens X) (f : X ⟶ Y) :=
  ∀ p a, G.W p a ⊓ pull f ⊥ ≤ ⊥

omit [SubobjectComplete C] in
lemma faithful (G : Engine pens X) (f : X ⟶ Y) [Mono f] : G.Faithful f := by
  intro p a
  rw [← push_bot f, pull_push_of_mono]
  exact inf_le_right

variable [SubobjectUpper C]

lemma Link.reflect [DecidableEq K] (h : G.Link G' f q 0)
    (faithful : G.Faithful f) (t : L.S.Touch q 0) (w : q.width ≤ 0) (a x) :
    G.D L.S a 0 ⊓ pull f (G'.band L β a x) ≤ G.band L β a x := by
  let b := h.bridge t
  rw [← add_zero x]
  nth_rw 2 [add_zero]
  refine b.reflects β (fun a y ↦ ?_) a x
  rw [add_zero]
  rcases le_total y 0 with hy|hy
  · exact inf_le_of_left_le (G.D_anti hy)
  obtain ⟨p,low,hp,e⟩ := L.S.exists_low le_rfl (L.S.mass * (y-0))
  rw [← G.W_sup_D le_rfl low hp hy e.ge,sup_comm,
    sup_inf_assoc_of_le _ (push_le_iff_le_pull.mp (by simpa using b.depth a y))]
  refine sup_le le_rfl (le_trans ?_ ((faithful p a).trans bot_le))
  refine le_inf inf_le_left ?_
  rw [← push_le_iff_le_pull, ← G'.W_inf_D_bot (by simpa using hp.add t) hy
    (p := p+q) (a := a) (S := L.S) (by rw [Pole.width_add,e]; linarith)]
  exact le_inf ((push_mono _ inf_le_left).trans (by simpa using h.wire p a))
    (push_le_iff_le_pull.mpr inf_le_right)

/-! ## All prolongations -/

variable (G)

omit [SubobjectUpper C] in
lemma W_le_bottom_depth (p : Pole) (S : Spot F) (a) : G.W p a ≤ G.D S a 0 := by
  have t : S.Touch (clamp p ⊔ 0) 0 := by
    intro l hl
    simpa using low_clamp p l (S.H_off hl)
  rw [← G.W_clamp]
  exact (G.W_mono le_sup_left le_rfl).trans (G.W_le_D t)

omit [SubobjectUpper C] in
lemma D_across (S : Spot F) (S' : Spot F') (a x) : G.D S a x ≤ G.D S' a 0 :=
  G.D_le fun _ _ ↦ G.W_le_bottom_depth ..

variable (T : Tower L F')

omit [SubobjectUpper C] in
lemma bridge_lift (i : T.ι) : G.Bridge G L (T.lift i) (𝟙 X) 0 0 where
  depth a x := by
    rw [push_id,add_zero,add_zero]
    exact G.D_le fun _ hp ↦ G.W_le_D (T.touch i hp)
  moveU _ _ _ _ := by simp [U,T.u,T.span]
  moveE _ _ _ _ := by simp [E,T.e,T.span]

private lemma reflect_depth_wire {p} (hp : L.S.Touch p 0) (hx : 0 ≤ x)
    (w : R ≤ G.W p a) (h : ∀ i, R ≤ G.D (T.lift i).S a x) : R ≤ G.D L.S a x := by
  classical
  let cut i := p - (x-0) • (T.lift i).S.cell.pole
  have hi (i) : R ≤ G.W (cut i) a :=
    G.W_inf_D (T.touch i hp) hx ▸ le_inf w (h i)
  have claim (s : Finset T.ι) : ∃ q, R ≤ G.W q a ∧ q ≤ p ∧ ∀ i ∈ s, q ≤ cut i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,w,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨q,g,l,b⟩ := ih
      refine ⟨q ⊓ cut i, by rw [← G.W_inf]; exact le_inf g (hi i), inf_le_left.trans l,
        ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact inf_le_right
      exact inf_le_left.trans (b _ h)
  obtain ⟨q,g,l,b⟩ := claim Finset.univ
  refine (g.trans (G.W_mono ?_ le_rfl)).trans (G.W_le_D (hp.cut x))
  intro v
  by_cases hv : v ∈ L.S.cell.set
  · obtain ⟨i,hi⟩ := (T.cover v).mp hv
    simpa [cut,hv,hi] using b i (Finset.mem_univ _) v
  · simpa [hv] using l v

lemma reflect_lifts [DecidableEq K] (a x) :
    G.band L β a x = ⨅ i, G.band (T.lift i) β a x := by
  apply le_antisymm
  · exact le_iInf fun i ↦ by simpa using (G.bridge_lift T i).map β a x
  let i : T.ι := Classical.ofNonempty
  refine le_trans (le_inf ((iInf_le _ i).trans ((G.band₀ _ β ..).trans
    (G.D_across _ L.S ..))) ?_)
    (Bridge.reflects_family β (G.bridge_lift T) ?_ a x)
  · simp
  intro a y
  rw [pull_id,add_zero]
  rcases le_total y 0 with hy|hy
  · exact inf_le_of_left_le (G.D_anti hy)
  rw [inf_comm]
  rw [Chassis.D]
  rw [inf_iSup_of_directed]
  · exact iSup_le fun p ↦ G.reflect_depth_wire T p.2 hy inf_le_right
      (fun i ↦ inf_le_left.trans (iInf_le _ i))
  exact fun p q ↦ ⟨⟨_,p.2.sup q.2⟩,G.W_mono le_sup_left le_rfl,G.W_mono le_sup_right le_rfl⟩

end

/-! ## Bounded representatives -/

variable {F : Level} (L : Site F pens) (β : Tilt K)
  {a b c : K → ℚ} {x y z : ℝ} {R R' : Subobject X}

def Boxed (a) (R) := ∃ p, R ≤ G.W p a

namespace Boxed

variable {G}

lemma wire (p a) : G.Boxed a (G.W p a) := ⟨_,le_rfl⟩

lemma sub (h : G.Boxed a R) (le : R' ≤ R) : G.Boxed a R' :=
  let ⟨p,h⟩ := h; ⟨p,le.trans h⟩

lemma sup (h : G.Boxed a R) (g : G.Boxed a R') : G.Boxed a (R ⊔ R') :=
  let ⟨p,h⟩ := h; let ⟨q,g⟩ := g
  ⟨p ⊔ q, sup_le (h.trans (G.W_mono le_sup_left le_rfl))
    (g.trans (G.W_mono le_sup_right le_rfl))⟩

lemma Us (h : G.Boxed (a-b) R) (hb : 0 ≤ b) :
    G.Boxed a ((G.Us L b).act R) := by
  classical
  have each (k) : ∃ q, G.Cost (G.U L k (b k)) (mark k (b k)) q := by
    obtain ⟨_,hc⟩ := G.cost_uniform (L.valid_u k)
    have e := hc _ (div_nonneg (hb k) (L.span_pos k).le)
    rw [← mark_smul,div_mul_cancel₀ _ (L.span_pos k).ne'] at e
    exact ⟨_,e⟩
  choose q hq using each
  have cost := Cost.prod (S := Finset.univ) (fun k _ ↦ hq k)
  obtain ⟨p,h⟩ := h
  have le := cost p (a-b)
  rw [sum_mark,sub_add_cancel] at le
  exact ⟨_,(Op.mono _ h).trans le⟩

variable [SubobjectComplete C] [SubobjectUpper C] {S : Spot F}

lemma touch (h : G.Boxed a R) (le : R ≤ G.D S a x) :
    ∃ p, S.Touch p x ∧ R ≤ G.W p a := by
  obtain ⟨q,h⟩ := h
  have t : S.Touch (clamp q ⊔ 0) 0 := fun l hl ↦ by
    simpa using low_clamp q l (S.H_off hl)
  have hw := h.trans ((G.W_clamp q a).ge.trans
    (G.W_mono (show clamp q ≤ _ from le_sup_left (b := 0)) le_rfl))
  refine ⟨_,t.cut x,?_⟩
  rcases le_total 0 x with hx|hx
  · rw [← G.W_inf_D t hx]; exact le_inf hw le
  · refine hw.trans (G.W_mono (le_sub_iff_add_le.mpr (add_le_of_nonpos_right ?_)) le_rfl)
    exact smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) S.cell.pole_nonneg

lemma rep (h : x ≤ y) :
    ∃ A, G.Boxed a A ∧ A ≤ G.D S a x ∧ G.D S a x ≤ A ⊔ G.D S a y := by
  rw [← G.D_clamp S a x, ← G.D_clamp S a y]
  obtain ⟨p,l,t,w⟩ := S.exists_low (posPart_nonneg x) (S.mass * (y⁺-x⁺))
  exact ⟨_,wire p _,G.W_le_D t,(G.W_sup_D (posPart_nonneg _) l t (posPart_mono h) w.ge).ge⟩

end Boxed

section
variable [SubobjectComplete C] [SubobjectUpper C] [DecidableEq K]

lemma boxed_mesh (h : y < x) (box : G.Boxed a R) (r : R ≤ G.band L β a x)
    (P : Subobject X → Prop)
    (weaken : ∀ {A B}, A ≤ B → P B → P A)
    (add : ∀ {A B}, G.Boxed a A → G.Boxed a B → P A → P B → P (A ⊔ B))
    (base : ∀ {b A}, 0 ≤ b → G.Boxed (a-b) A → A ≤ G.D L.S (a-b) (y-β.cap b) →
      P ((G.Us L b).act A)) : P R := by
  let D := G.D L.S a y
  let Q A := ∃ B, G.Boxed a B ∧ P B ∧ A ≤ B ⊔ D
  have fine : Q (G.band L β a x) := by
    refine G.mesh L β h Q ?_ ?_ ?_
    · rintro _ _ hab ⟨B,b,g,l⟩
      exact ⟨B,b,g,hab.trans l⟩
    · rintro _ _ ⟨A,u,f,l⟩ ⟨B,v,g,k⟩
      exact ⟨_,u.sup v,add u v f g,(sup_le_sup l k).trans (le_of_eq (by rw [sup_sup_sup_comm, sup_idem]))⟩
    intro b hb
    obtain ⟨A,u,l,k⟩ := Boxed.rep (G := G) (a := a-b) (S := L.S)
      (sub_le_self y (β.cap_nonneg hb))
    refine ⟨_,u.Us L hb,base hb u l,(Op.mono _ k).trans ?_⟩
    rw [Op.act_sup]
    exact sup_le_sup le_rfl ((G.shift_Us L hb).cut ..)
  obtain ⟨B,v,g,k⟩ := fine
  let J := (R ⊔ B) ⊓ D
  have jb : G.Boxed a J := (box.sup v).sub inf_le_left
  have pj : P J := by
    simpa using base (b := 0) (A := J) le_rfl (by simpa) (by simp [J,D])
  refine weaken ?_ (add jb v pj g)
  unfold J
  rw [inf_sup_assoc_of_le _ le_sup_right,sup_comm D]
  exact le_inf le_sup_left (r.trans k)

end

/-! ## Pairings -/

variable {Z : C} (G' : Engine pens Y) (H : Engine pens Z)

/-- The subobject-level pairing we need:
monotone (outside wires one may totalize, e.g. by top),
subadditive on bounded subobjects,
costs add, and U factors can be executed on the result. -/
structure Pairing where
  pair : Subobject X → Subobject Y → Subobject Z
  mono : ∀ {A A' B B'}, A ≤ A' → B ≤ B' → pair A B ≤ pair A' B'
  left : ∀ {a b A A' B}, G.Boxed a A → G.Boxed a A' → G'.Boxed b B →
    pair (A ⊔ A') B ≤ pair A B ⊔ pair A' B
  right : ∀ {a b A B B'}, G.Boxed a A → G'.Boxed b B → G'.Boxed b B' →
    pair A (B ⊔ B') ≤ pair A B ⊔ pair A B'
  wire : ∀ p q a b, pair (G.W p a) (G'.W q b) ≤ H.W (p+q) (a+b)
  tails : ∀ {F} (L : Site F pens) {a b c d A B}, 0 ≤ c → 0 ≤ d →
    G.Boxed a A → G'.Boxed b B →
    pair ((G.Us L c).act A) ((G'.Us L d).act B) ≤
      (H.Us L c).act ((H.Us L d).act (pair A B))

variable {G G' H} [SubobjectComplete C] [SubobjectUpper C] [DecidableEq K]

lemma Pairing.band (P : G.Pairing G' H) {A B}
    (u : G.Boxed a A) (v : G'.Boxed b B)
    (l : A ≤ G.band L β a x) (k : B ≤ G'.band L β b y) :
    P.pair A B ≤ H.band L β (a+b) (x+y) := by
  refine H.band_left L β fun t ht ↦ ?_
  obtain ⟨r,hr,hr'⟩ := exists_between (sub_lt_iff_lt_add.mpr ht)
  refine G.boxed_mesh L β hr' u l (fun R ↦ P.pair R B ≤ _)
    (fun e h ↦ (P.mono e le_rfl).trans h)
    (fun e e' h k ↦ (P.left e e' v).trans (sup_le h k))
    fun {c R} hc h l ↦ ?_
  refine G'.boxed_mesh L β (y := t-r) (by linarith) v k (fun S ↦ P.pair _ S ≤ _)
    (fun e h ↦ (P.mono le_rfl e).trans h)
    (fun e e' g k ↦ (P.right (h.Us L hc) e e').trans (sup_le g k))
    fun {d S} hd g k ↦ ?_
  obtain ⟨p,hp,u⟩ := h.touch l
  obtain ⟨q,hq,v⟩ := g.touch k
  have wire := (P.mono u v).trans ((P.wire ..).trans (H.W_le_D (hp.add hq)))
  rw [
    show r - β.cap c + (t-r-β.cap d) = t - β.cap (c+d) by rw [Tilt.cap_add]; ring,
    ← add_sub_add_comm] at wire
  refine (P.tails L hc hd h g).trans ?_
  rw [← Op.mul_act]
  refine (Op.mono _ wire).trans ?_
  rw [← (H.Us_add L hc hd).act_D]
  exact H.gen_band L β (add_nonneg hc hd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine

module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.PilePi
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Relay
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Fan
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Banner

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S} {a : ℝ}

namespace Scroll

variable {g h : Scroll S D}

@[instance_reducible] def slice (g : Scroll S D) (k : ℕ) : Scroll S D :=
  { g with
    card i := Gen.slice (g.card i) (g.wt i) k
    caged := g.caged
    bound := g.bound }

lemma slice_T (g : Scroll S D) (k i r x) :
    ((g.slice k).card i).T r x = if g.wt i x = k then (g.card i).T r x else 0 := rfl

lemma Rel.slice (k : ℕ) : Rel g h → Rel (g.slice k) (h.slice k) := by
  rintro ⟨e,p⟩
  refine ⟨e,p.mono fun i hi => ?_⟩
  obtain ⟨f,H⟩ := hi
  refine ⟨f,H.rel,H.score,fun r x => ?_, H.wt⟩
  rw [slice_T, slice_T, H.wt, H.T]
  rfl

@[instance_reducible] def erase (g : Scroll S D) : Scroll S D := plain g.caged

lemma Rel.erase : Rel g h → Rel g.erase h.erase := by
  rintro ⟨e,p⟩
  refine ⟨e,p.mono fun i hi => ?_⟩
  obtain ⟨f,H⟩ := hi
  exact ⟨f,H.rel,H.score,H.T,fun _ => rfl⟩

lemma slice_mul_erase (g h : Scroll S D) (k : ℕ) :
    Rel ((g.mul h.erase).slice k) ((g.slice k).mul h.erase) := by
  refine ⟨.refl _, Eventually.of_forall fun i =>
    ⟨.refl _, fun _ _ _ => .rfl, fun _ => rfl, ?_, fun _ => rfl⟩⟩
  refine (forall_pack _).mpr fun r s x => ?_
  rw [slice_T]
  change (if g.wt i x.1 = k then (g.card i).T r x.1 * (h.card i).T s x.2 else 0) =
    ((g.slice k).card i).T r x.1 * (h.card i).T s x.2
  rw [slice_T, ite_mul, zero_mul]

end Scroll

namespace Pile

def slice (x : Pile S D) (k : ℕ) : Pile S D :=
  Quotient.map (fun g => Scroll.slice g k) (fun _ _ => Scroll.Rel.slice k) x

def erase : Pile S D →* Pile S D where
  toFun := Quotient.map Scroll.erase (fun _ _ => Scroll.Rel.erase)
  map_one' := rfl
  map_mul' x y := by cases x; cases y; rfl

lemma erase_erase (x : Pile S D) : erase (erase x) = erase x := by cases x; rfl

lemma live_erase (x : Pile S D) : (erase x).Live ↔ x.Live := by cases x; rfl

lemma slice_mul_erase (x y : Pile S D) (k : ℕ) :
    (x * erase y).slice k = x.slice k * erase y := by
  cases x; cases y; exact (Scroll.slice_mul_erase ..).pile

end Pile

lemma Hand.price_erase [ScoreAPI] (F : Hand s D) (x : Pile S D) :
    F.price (Pile.erase x) = F.price x := by cases x; rfl

lemma Hand.picker_iff [ScoreAPI] (F : Hand s D) :
    F.Picker ↔
      ∀ x : Pile S D, x.Live → ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 0 < n ∧ ∃ k : ℕ,
          n • F.price x ≤ F.price ((x ^ n).slice k) + ↑(Money.cast s.u (n * ε)) := by
  constructor
  · intro p x
    cases x using Pile.ind
    rename_i g
    intro h ε hε
    obtain ⟨n,hn,k,hk⟩ := p g.caged h g.wt g.bound ε hε
    exact ⟨n,hn,k,by rw [← Scroll.pile_pi_const]; exact hk⟩
  · intro p L g hg lg w hw ε hε
    let g' : Scroll S D := ⟨L,g,hg,w,hw⟩
    obtain ⟨n,hn,k,hk⟩ := p g'.pile lg ε hε
    rw [← Scroll.pile_pi_const] at hk
    exact ⟨n,hn,k,hk⟩

/-! ## Turns -/

namespace Scroll

abbrev Control (g : Scroll S D) := ∀ i, g.X i → Hom g.lay g.lay

def Visible (g : Scroll S D) (a : ℝ) (σ : g.Control) : Prop :=
  ∀ᶠ i in S.u, (g.card i).view.Has 0 (σ i) ∧ (g.card i).view.Has (D.spot a) (σ i)

@[instance_reducible] def twirl (g : Scroll S D) (σ : g.Control) : Scroll S D :=
  { g with
    card i := D.twirl (g.card i) (σ i)
    caged := g.caged
    bound := g.bound }

lemma twirl_T (g : Scroll S D) (σ : g.Control) (i r x) :
    ((g.twirl σ).card i).T r x = (g.card i).T (((σ i x).relabel D.alpha).symm r) x := rfl

lemma live_twirl (g : Scroll S D) (σ : g.Control) :
    Live S.u (g.twirl σ).card ↔ Live S.u g.card := by
  refine eventually_congr (Eventually.of_forall fun i => ?_)
  constructor
  · intro h; obtain ⟨r,x,p⟩ := Gen.exists_ne_T h
    rw [twirl_T] at p
    exact Gen.T_ne p
  · intro h; obtain ⟨r,x,p⟩ := Gen.exists_ne_T h
    apply Gen.T_ne (g := (g.twirl σ).card i) (r := (σ i x).relabel D.alpha r) (x := x)
    rw [twirl_T]
    simpa only [Equiv.symm_apply_apply]

omit [CharZero K] in
lemma relabel_append_symm {M : Layout τ} (e : Hom L L) (d : Hom M M)
    (r : D.Let L) (s : D.Let M) :
    ((e.append d).relabel D.alpha).symm (pack L M D.alpha (r,s)) =
      pack L M D.alpha ((e.relabel D.alpha).symm r, (d.relabel D.alpha).symm s) := by
  apply ((e.append d).relabel D.alpha).injective
  rw [Equiv.apply_symm_apply, Hom.relabel_append,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma twirl_mul (g h : Scroll S D) (σ : g.Control) (ρ : h.Control) :
    Rel ((g.mul h).twirl (fun i x => (σ i x.1).append (ρ i x.2)))
      ((g.twirl σ).mul (h.twirl ρ)) := by
  refine ⟨.refl _, Eventually.of_forall fun i =>
    ⟨.refl _, fun _ _ _ => .rfl, fun _ => rfl, ?_, fun _ => rfl⟩⟩
  refine (forall_pack _).mpr fun r s x => ?_
  rw [twirl_T]
  erw [relabel_append_symm]
  rfl

end Scroll

namespace Pile

def Turn (a : ℝ) (x y : Pile S D) : Prop :=
  ∃ (g : Scroll S D) (σ : g.Control), g.Visible a σ ∧
    g.pile = x ∧ (g.twirl σ).pile = y

variable {x y : Pile S D}

lemma Turn.refl (a : ℝ) (x : Pile S D) : Turn a x x := by
  obtain ⟨g⟩ := x
  exact ⟨g, fun _ _ => .refl _, Eventually.of_forall fun _ =>
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, rfl, rfl⟩

lemma Turn.live : Turn a x y → (x.Live ↔ y.Live) := by
  rintro ⟨g,σ,_,rfl,rfl⟩; exact (g.live_twirl σ).symm

lemma Turn.slice (k : ℕ) : Turn a x y → Turn a (x.slice k) (y.slice k) := by
  rintro ⟨g,σ,p,rfl,rfl⟩; exact ⟨g.slice k, σ, p, rfl, rfl⟩

lemma Turn.mul {z w : Pile S D} : Turn a x y → Turn a z w → Turn a (x*z) (y*w) := by
  rintro ⟨g,σ,p,rfl,rfl⟩ ⟨h,ρ,q,rfl,rfl⟩
  refine ⟨g.mul h, _, ?_, rfl, (g.twirl_mul h σ ρ).pile⟩
  filter_upwards [p,q] with i hi hj
  exact ⟨fun _ _ h => congrArg₂ _ (hi.1 h.1) (hj.1 h.2),
    fun _ _ h => congrArg₂ _ (hi.2 h.1) (hj.2 h.2)⟩

lemma Turn.pow (h : Turn a x y) (n : ℕ) : Turn a (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl ..
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Turn.price [ScoreAPI] {F : Hand s D} (h : F.Relay a) :
    Turn a x y → F.price y = F.price x := by
  rintro ⟨g,σ,p,rfl,rfl⟩; exact h g.caged σ p

end Pile

/-! ## Fanning -/

lemma two_rel (p q : Plane) {B : Type} (r : Plane) (x y : B) :
    (two p q B).rel r x y ↔ (r = p ∨ r = q → x = y) := or_imp.symm

namespace Scroll

@[instance_reducible] def banner (S : Setup K I) (D : Decor τ) (a : ℝ) (B : Type)
    [Finite B] : Scroll S D :=
  plain (caged_const (D.blank (Gen.banner K B {D.spot a})))

variable {B : Type} [Finite B]

lemma banner_view (i : I) :
    ((banner S D a B).card i).view = two 0 (D.spot a) B := by
  refine View.ext fun p x y => ?_
  change (p ∈ ({0,D.spot a} : Finset Plane) → x = y) ↔ _
  simp [two_rel]

lemma banner_live [Nonempty B] : (banner S D a B).pile.Live := by
  refine Eventually.of_forall fun _ =>
    Gen.T_ne (r := Classical.arbitrary _) (x := (Classical.arbitrary B)) ?_
  exact one_ne_zero

lemma price_banner [ScoreAPI] [WidthAPI] (F : Hand s D) (ha : 0 < a) (B : Type)
    [Finite B] [Nonempty B] :
    F.price (banner S D a B).pile = ↑(Money.cast s.u (a * Real.log (Nat.card B))) := by
  change F.val (fun _ => D.blank (Gen.banner K B {D.spot a})) = _
  rw [F.val_blank (caged_const _), s.ask_banner]
  simp [width_pair, Decor.spot, norm_smul, D.unit, abs_of_pos ha, Spec.mkMoney_const]

end Scroll

variable {B : Type} [Finite B]

omit [CharZero K] in
lemma Caged.fan {u : Ultrafilter I} {g : I → Card K D L} (hg : Caged u g)
    (a : ℝ) (σ : B → Hom L L) : Caged u (fun i => D.fan a σ (g i)) := by
  let z : Gen K Unit :=
    { X := B, view := two 0 (D.spot a) B,
      sep := (View.separates_atom 0 B).mono le_sup_left, s := 0, hs := .zero, T := 0 }
  exact hg.prod (caged_const z)

namespace Scroll

@[instance_reducible] def fan (g : Scroll S D) (a : ℝ) (σ : B → Hom g.lay g.lay) :
    Scroll S D where
  lay := g.lay
  card i := D.fan a σ (g.card i)
  caged := g.caged.fan _ _
  wt i x := g.wt i x.1
  bound := g.bound.imp fun _ h i x => h i x.1

lemma fan_turn (g : Scroll S D) (a : ℝ) (σ : B → Hom g.lay g.lay) :
    Pile.Turn a (g.pile * (banner S D a B).pile) (g.fan a σ).pile := by
  refine ⟨g.fan a (fun _ : B => .refl _), fun _ x => σ x.2, ?_, ?_, rfl⟩
  · exact Eventually.of_forall fun _ => ⟨fun _ _ h => congrArg σ (h.2.1 rfl),
      fun _ _ h => congrArg σ (h.2.2 rfl)⟩
  symm
  rw [← pile_mul]
  refine Rel.pile ⟨.right _, Eventually.of_forall fun i =>
    ⟨.refl _, ?_, fun _ => add_zero _, ?_, fun _ => rfl⟩⟩
  · intro p x y; refine and_congr .rfl ?_
    rw [banner_view]; rfl
  · exact (forall_pack _).mpr fun _ _ _ => mul_one _

lemma price_fan [ScoreAPI] [WidthAPI] {F : Hand s D} (ha : 0 < a) (r : F.Relay a)
    (g : Scroll S D) [Nonempty B] (σ : B → Hom g.lay g.lay) :
    F.price (g.fan a σ).pile = F.price g.pile + ↑(Money.cast s.u (a * Real.log (Nat.card B))) := by
  rw [(g.fan_turn a σ).price r, F.price_mul, price_banner F ha]

/-! ## Tags -/

def post {M N : Layout τ} (e : Hom M N) : Hom L M ≃ Hom L N :=
  ⟨fun σ => σ.trans e, fun σ => σ.trans e.symm,
    fun σ => by simp [Hom.trans_assoc], fun σ => by simp [Hom.trans_assoc]⟩

def pre {M N : Layout τ} (e : Hom N L) : Hom L M ≃ Hom N M :=
  ⟨fun σ => e.trans σ, fun σ => e.symm.trans σ,
    fun σ => by simp [← Hom.trans_assoc], fun σ => by simp [← Hom.trans_assoc]⟩

def conjugate {M : Layout τ} (e : Hom L M) : Hom L L ≃ Hom M M :=
  (post e).trans (pre e.symm)

@[instance_reducible] def tag (g : Scroll S D) (a : ℝ) := g.fan a id

lemma tag_T (g : Scroll S D) (a : ℝ) (i r x) :
    ((g.tag a).card i).T r x = (g.card i).T ((x.2.relabel D.alpha).symm r) x.1 := rfl

lemma Rel.tag (a : ℝ) {g h : Scroll S D} : Rel g h → Rel (g.tag a) (h.tag a) := by
  rintro ⟨e,p⟩
  refine ⟨e,p.mono fun i hi => ?_⟩
  obtain ⟨f,H⟩ := hi
  refine ⟨f.prodCongr (conjugate e), ?_, fun x => H.score x.1,
    ?_, fun x => H.wt x.1⟩
  · intro p x y; refine and_congr (H.rel ..) ?_
    change (two 0 (D.spot a) _).rel p x.2 y.2 ↔
      (two 0 (D.spot a) _).rel p (conjugate e x.2) (conjugate e y.2)
    rw [two_rel,two_rel]
    exact imp_congr_right fun _ => (conjugate e).injective.eq_iff.symm
  · rintro r ⟨x,σ⟩
    rw [tag_T, tag_T, H.T]
    change (h.card i).T (e.relabel D.alpha ((σ.relabel D.alpha).symm r)) (f x) =
      (h.card i).T (((e.symm.trans (σ.trans e)).relabel D.alpha).symm (e.relabel D.alpha r)) (f x)
    simp

lemma tag_twirl {g : Scroll S D} {σ : g.Control} (p : g.Visible a σ) :
    Rel ((g.twirl σ).tag a) (g.tag a) := by
  refine ⟨.refl _, p.mono fun i hi =>
    ⟨.prodShear (.refl _) (fun x => pre (σ i x)), ?_,
      fun _ => rfl, ?_, fun _ => rfl⟩⟩
  · rintro q ⟨x,ρ⟩ ⟨y,d⟩
    refine and_congr_right (a := (g.card i).view.rel q x y) fun h => ?_
    change (two 0 (D.spot a) _).rel q ρ d ↔
      (two 0 (D.spot a) _).rel q (pre (σ i x) ρ) (pre (σ i y) d)
    rw [two_rel,two_rel]
    refine imp_congr_right fun hq => ?_
    have e : σ i x = σ i y := by
      rcases hq with rfl|rfl
      · exact hi.1 h
      · exact hi.2 h
    rw [e, Equiv.apply_eq_iff_eq]
  · rintro r ⟨x,ρ⟩
    rw [tag_T,tag_T,twirl_T]
    change _ = (g.card i).T ((((σ i x).trans ρ).relabel D.alpha).symm r) x
    rw [Hom.relabel_trans]; rfl

end Scroll

namespace Pile

def tag (x : Pile S D) (a : ℝ) : Pile S D :=
  Quotient.map (fun g => Scroll.tag g a) (fun _ _ => Scroll.Rel.tag a) x

def rent (x : Pile S D) (a : ℝ) : ℝ :=
  Quotient.lift (fun g : Scroll S D => Stamp.rent a g.lay)
    (by rintro g h ⟨e,_⟩; unfold Stamp.rent; rw [Nat.card_congr (Scroll.conjugate e)]) x

lemma Turn.tag {x y : Pile S D} : Turn a x y → x.tag a = y.tag a := by
  rintro ⟨g,σ,p,rfl,rfl⟩
  exact (Scroll.tag_twirl p).symm.pile

lemma Turn.rent {x y : Pile S D} : Turn a x y → x.rent a = y.rent a := by
  rintro ⟨_,_,_,rfl,rfl⟩; rfl

lemma tag_erase (x : Pile S D) (a : ℝ) : (erase x).tag a = erase (x.tag a) := by
  cases x; rfl

lemma rent_erase (x : Pile S D) (a : ℝ) : (erase x).rent a = x.rent a := by
  cases x; rfl

lemma live_tag (x : Pile S D) (a : ℝ) : (x.tag a).Live ↔ x.Live := by
  obtain ⟨g⟩ := x
  refine (g.fan_turn a id).live.symm.trans ?_
  rw [live_mul]
  exact and_iff_left Scroll.banner_live

end Pile

namespace Hand

variable [ScoreAPI] [WidthAPI] {E F : Hand s D}

lemma price_slice_tag (ha : 0 < a) (r : F.Relay a) (x : Pile S D) (n k : ℕ) :
    F.price (((x.tag a) ^ n).slice k) =
      F.price ((x ^ n).slice k) + n • (↑(Money.cast s.u (x.rent a)) : WithBot (Money s.u)) := by
  cases x using Pile.ind with
  | mk g =>
    let b := (Scroll.banner S D a (Hom g.lay g.lay)).pile
    have h : Pile.Turn a (g.pile * Pile.erase b) (g.pile.tag a) := g.fan_turn a id
    rw [((h.pow n).slice k).price r, mul_pow, ← map_pow, Pile.slice_mul_erase,
      price_mul, price_erase, price_pow, Scroll.price_banner F ha]
    rfl

lemma price_tag (ha : 0 < a) (r : F.Relay a) (x : Pile S D) :
    F.price (x.tag a) = F.price x + ↑(Money.cast s.u (x.rent a)) := by
  obtain ⟨g⟩ := x; exact Scroll.price_fan ha r g id

def Tight (E F : Hand s D) (a : ℝ) : Prop :=
  ∀ x : Pile S D, x.Live → ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, 0 < n ∧ ∃ y : Pile S D, y.Live ∧
      let z := x ^ n * y
      F.price z + ↑(Money.cast s.u (z.rent a)) ≤
        E.price (z.tag a) + ↑(Money.cast s.u (n * ε))

omit [WidthAPI] in
lemma Tight.erase (tight : Tight E F a) (x : Pile S D) (hx : x.Live)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : Pile S D, y.Live ∧
      let z := x ^ n * Pile.erase y
      F.price z + ↑(Money.cast s.u (z.rent a)) ≤
        E.price (z.tag a) + ↑(Money.cast s.u (n * ε)) := by
  obtain ⟨n,hn,y,hy,h⟩ := tight x hx ε hε
  refine ⟨n,hn,y,hy,?_⟩
  intro z
  have e : Pile.erase z = Pile.erase (x ^ n * y) := by
    simp [z, map_mul, Pile.erase_erase]
  rw [← F.price_erase z, ← Pile.rent_erase z,
    ← E.price_erase, ← Pile.tag_erase, e, Pile.tag_erase,
    Pile.rent_erase, F.price_erase, E.price_erase]
  exact h

end Hand

lemma Pile.Live.pow {x : Pile S D} (h : x.Live) (n : ℕ) : (x ^ n).Live := by
  induction n with
  | zero => rw [pow_zero]; exact live_one
  | succ n ih => rw [pow_succ, live_mul]; exact ⟨ih,h⟩

lemma Hand.picker_step [ScoreAPI] [WidthAPI] {E F : Hand s D}
    (ha : 0 < a) (r : F.Relay a)
    (dom : ∀ x, E.price x ≤ F.price x)
    (tight : Tight E F a) (p : E.Picker) : F.Picker := by
  rw [picker_iff] at p ⊢
  intro x hx ε hε
  obtain ⟨n,hn,y,hy,h⟩ := tight.erase x hx (ε/2) (by positivity)
  let z := x ^ n * Pile.erase y
  have l : (z.tag a).Live := by
    rw [Pile.live_tag, Pile.live_mul, Pile.live_erase]; exact ⟨hx.pow n,hy⟩
  obtain ⟨m,hm,k,hk⟩ := p _ l (n * (ε/2)) (by positivity)
  replace hk := hk.trans (add_le_add (dom _) le_rfl)
  rw [price_slice_tag ha r] at hk
  have q := nsmul_le_nsmul_right h m
  change m • (F.price z + _) ≤ m • (E.price (z.tag a) + _) at q
  rw [nsmul_add, nsmul_add] at q
  replace q := q.trans (add_le_add hk le_rfl)
  rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul,
    add_assoc, ← WithBot.coe_add, ← map_nsmul, ← map_nsmul, ← map_add] at q
  rw [add_right_comm, WithBot.add_le_add_iff_right WithBot.coe_ne_bot,
    show m * (n * (ε/2)) + m • (n * (ε/2)) = (↑(n*m) : ℝ) * ε by
      rw [Nat.cast_mul, nsmul_eq_mul]; ring,
    ← price_pow, mul_pow, ← pow_mul, ← map_pow, Pile.slice_mul_erase,
    price_mul, price_mul, price_erase, price_pow, add_right_comm,
    WithBot.add_le_add_iff_right (F.price_ne_bot.mpr (hy.pow m))] at q
  exact ⟨n*m, Nat.mul_pos hn hm, k, q⟩

end OAI.NumberTheory.BSD.RADCOM.Stamp

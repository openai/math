module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Impression

/-!
# Obtaining impressions of generators

Once an operation has been constructed and its local formula validated
(as `Sail` or directly on marked slots), it gives a column for its
profile. This is pointwise in the window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 P3 SharedCat Filter

namespace WX

variable {C : Context} (W : WX C) {r : W.α → Ration}

lemma Funded.eventually (g : W.Funded r) (a) :
    ∀ᶠ b in atTop, W.Pays r a b :=
  let ⟨b,h⟩ := g a
  (eventually_ge_atTop b).mono fun _ le => h.weaken le_rfl le

lemma eventually_depthPay [Subsingleton W.α] (r) (v : W.Plc) (t : W.Depth) :
    ∀ᶠ l in atTop, W.DepthPay r v l t := by
  cases isEmpty_or_nonempty W.α
  · exact Eventually.of_forall fun _ i => isEmptyElim i
  case inr h =>
    obtain ⟨j⟩ := h
    obtain ⟨s,h⟩ := ((r j).fee (v j)).low (-t j)
    filter_upwards [eventually_ge_atTop (Ctrl.const W.b.u (-s))] with l le
    intro i
    obtain rfl := Subsingleton.elim j i
    exact (r j).mono ((r j).spec _ _) (neg_le.mp (le j)) h

variable {W}
open _root_.CategoryTheory CategoryTheory

namespace Pose.Lays
variable {p q z : W.Pose} {X Y Z : Ribbon}
variable (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y))
variable (hz : z.Lays (fun _ => Z))
variable {d : W.T} {ps qs : List (Cut W.T)} {L : W.Depth}

abbrev blotSlot (_hx : p.Lays (fun _ => X)) := W.limb (p.word (fun _ => X))

abbrev bleed (r : W.station.Restr ps (hz.sheet L)) :
    hx.blotSlot ps ⟶ hx.proofSlot hz L :=
  QSlot.res _ _ _ ((hx.proof_slot ..).restr r)

/-- Touches a printed Sat whenever slot restrictions are available. -/
def Stencil (φ : X.Signal Y)
    (f : Sat (hx.blotSlot ps) (hy.blotSlot qs) d) : Prop :=
  ∀ ⦃L⦄ (i : W.station.Restr ps (hz.sheet L)) (j : W.station.Restr qs (hz.sheet L)),
    ∃ g : Sat (hx.proofSlot hz L) (hy.proofSlot hz L) d,
      Sat.Touches (hx.bleed hz i) (hy.bleed hz j) f g ∧ Printed hx hy hz L g φ

variable {hx hy hz}
variable {φ : X.Signal Y}
variable {f : Sat (hx.blotSlot qs) (hy.blotSlot qs) d}

lemma Stencil.prepend (h : Stencil hx hy hz φ f) {r} :
    Stencil hx hy hz φ (f.prepend (QSlot.res _ ps qs r)) := by
  intro L i j
  obtain ⟨_,t,g⟩ := h j j
  have k := t.prepend_left (QSlot.res _ ps qs r)
  unfold bleed at k
  rw [QSlot.res_comp] at k
  exact ⟨_,k,g⟩

lemma stencil_has
    {w : ∀ i, WOp (p.word (fun _ => X) i) (q.word (fun _ => Y) i)}
    (h : W.station.Has ps d w)
    (fit : Z.star.mask.Nonempty → ∀ L (s : W.Probe), ∀ k ∈ (w s.i).keys, (hz.press W.north L s).Fits k)
    (mat : ∀ i ℓ g, (w i).mat ℓ (g ∘ W.k i) = (Ribbon.normalize X Y).symm φ ℓ g) :
    Stencil hx hy hz φ (W.realize ps d w) := by
  intro L i _
  have x := hx.proof_slot hz L
  have y := hy.proof_slot hz L
  refine ⟨W.realize _ d w, ?_, ?_⟩
  · have e :
        (W.realize ps d w).descend (x.restr i) (y.restr i) =
          W.realize (hz.sheet L) d w := h.eval_descend x y i
    rw [← e]
    exact Sat.Touches.desc ..
  · by_cases ne : Z.star.mask.Nonempty
    · refine Printed.of_has _ _ _ _ (h.res x y i) (fit ne L) ?_
      intro s g
      rw [← mat s.i]
      congr 1
      exact funext (fun _ => (tone_k ..).symm)
    · exact Printed.dead _ _ _ _ ne

lemma Reach.trunk {t} (h : hx.Reach hz L t) :
    W.station.Restr hx.box.ps (hz.sheet L) :=
  (W.station.restr (List.subset_cons_of_subset _ (fun _ x => x))).trans h

namespace Sail
variable [Nonempty W.α] [Subsingleton W.α]
variable {m : X.wide C ⟶ Y.wide C} {f : Sat hx.sys hy.sys d}

lemma column_of_stencil
    (h : hx.Sail hy r (fun _ => m) f)
    (le : X.star ≤ Y.star) (lt : Y.star ≤ Z.star)
    (s : hx.Stencil hy hz φ f)
    (bank : ∀ a b, W.Pays r a b →
      hy.Bank (W.trunk (q.word (fun _ => Y))) (hx.gain hy a b - d)) :
    hx.Column hy hz (m.localMap (.infinite ratInf)) φ := by
  intro a
  filter_upwards [h.funded.eventually W a] with b pay
  obtain ⟨P,hp,g⟩ := bank a b pay
  have e : d ≤ hx.gain hy a b + P := sub_nonneg.mp (by rw [←sub_add_eq_add_sub]; exact g.le)
  refine ⟨P,hp.mono (hy.toFits.seats hz.toFits Classical.ofNonempty lt),fun L => ?_⟩
  filter_upwards [hy.eventually_reach hz lt b L] with t j
  filter_upwards [W.eventually_depthPay r W.north t, hx.eventually_reach hz (le.trans lt) a L]
    with l stop i
  obtain ⟨_,touch,print⟩ := s i.trunk j.trunk
  refine ⟨i, j, _,
    _, h.onR pay (W.north.fromCap_eq a) (W.north.fromCap_eq b) stop, ?_, print.relax e⟩
  exact Sat.Touches.res_snip_advance (h.paid pay)
    (h.snipsR pay (W.north.fromCap_eq _) (W.north.fromCap_eq _) stop) touch
    ((hx.proof_slot ..).restr i) ((hy.proof_slot ..).restr j) e (le_add_of_nonneg_right P.2)

end Sail
lemma stencil_single
    {w : ∀ i, WOp (p.word (fun _ => X) i) (q.word (fun _ => Y) i)} {key : W.α → WKey W.I}
    (h : W.station.Has ps d w) (hs : ∀ i, (w i).Single (key i))
    (fit : Z.star.mask.Nonempty → ∀ L (s : W.Probe), (hz.press W.north L s).Fits (key s.i))
    (mat : ∀ i ℓ g, (w i).mat ℓ (g ∘ W.k i) = (Ribbon.normalize X Y).symm φ ℓ g) :
    Stencil hx hy hz φ (W.realize ps d w) := by
  refine stencil_has h ?_ mat
  intro ne L s k hk
  rcases hs _ _ hk with rfl|rfl|rfl
  · exact .glob
  · exact fit ne ..
  · exact (fit ne ..).rev

open Ribbon

lemma Sail.column_go [Nonempty W.α] [Subsingleton W.α]
    {m : X.wide C ⟶ Y.wide C}
    (hs : X.Switch Y) (lt : Y.star ≤ Z.star)
    (h : hx.Sail hy (fun _ => .switch X Y) (fun _ => m) (hx.goSat hy fun _ => hs.star)) :
    hx.Column hy hz (m.localMap (.infinite ratInf)) (signal X Y (identity X Y)) := by
  refine h.column_of_stencil hs.star lt ?_ (fun _ _ pay =>
    hx.switch_bank hy (W.edgeRules hy.valid_word) (fun _ => hs) pay)
  unfold goSat
  refine Stencil.prepend ?_
  refine stencil_single (hx.go_has hy (fun _ => hs)) (fun i => hy.go_single p i) ?_
    (fun i => hx.mat_go i hy.toFits hs)
  intro ne L s
  exact hx.gate_prints hy hz W.north L s hs.star lt ne

lemma Sail.column_unary [Nonempty W.α] [Subsingleton W.α]
    {x y : Wrd Unit}
    {tx : p.Lays (fun _ => X.tag x)} {ty : p.Lays (fun _ => X.tag y)}
    {m : (X.tag x).wide C ⟶ (X.tag y).wide C} {a : Matrix y.ι x.ι ℤ}
    (ha : Wrd.UnaryCtrl W.b.u (fun _ => x) (fun _ => y) (fun _ => a))
    (lt : X.star ≤ Z.star)
    (h : tx.Sail ty (fun _ => .free) (fun _ => m) (tx.unarySat ty fun _ => a)) :
    tx.Column ty hz (m.localMap (.infinite ratInf)) (color (X.tag x) (X.tag y) a) := by
  refine h.column_of_stencil le_rfl lt ?_ ?_
  · refine stencil_single (key := fun _ => .glob) (tx.unary_has (Log.Budget.light_finite _) ha)
      ?_ (fun _ _ _ => .glob) ?_
    · intro i k hk
      exact .inl (List.mem_singleton.mp hk)
    · intro i ℓ g
      rw [color_eq,AddEquiv.symm_apply_apply]
      rfl
  · intro a b pay
    apply Bank.nonneg
    rw [sub_zero]
    exact ty.gain_self pay

lemma stencil_reset
    (e : X.star = Y.star) (c : X.coeff = Y.coeff) (eq : p = q)
    (w : hx.box.w = hy.box.w) :
    hx.Stencil hy hz (signal X Y (identity X Y))
      (hx.resSat hy (fun _ => e.le) w) := by
  obtain ⟨_,_,_,_⟩ := Y
  dsimp only at e c
  subst_vars
  change hx.Stencil hx hz (signal X X (identity X X))
    ((Sat.id _).prepend (hx.first hy (fun _ => le_rfl)))
  have e : signal X X (identity X X) = 1 := by funext ℓ g; simp
  rw [e]
  apply Stencil.prepend
  exact fun {_} _ _ => ⟨_,Sat.Touches.id _,Printed.id _ _ _⟩

lemma Sail.column_reset [Nonempty W.α] [Subsingleton W.α]
    {m : X.wide C ⟶ Y.wide C}
    (v : W.Plc) (hs : ∀ i, X.Reset Y (v i))
    (le : X.star ≤ Y.star) (w : hx.box.w = hy.box.w)
    (lt : Y.star ≤ Z.star) (eq : p = q)
    (h : hx.Sail hy (fun i => .reset X Y (v i)) (fun _ => m) (hx.resSat hy (fun _ => le) w)) :
    hx.Column hy hz (m.localMap (.infinite ratInf)) (signal X Y (identity X Y)) := by
  obtain ⟨i⟩ : Nonempty W.α := inferInstance
  refine h.column_of_stencil le lt (stencil_reset (hs i).star (hs i).coeff eq w) ?_
  intro a b pay
  rw [sub_zero]
  exact hx.reset_bank hy (W.edgeRules hy.valid_word) hs pay

variable {m : Pen C X Y} {a b : W.Cap} {l t : W.Depth}

lemma Stencil.relax {f : Sat (hx.blotSlot ps) (hy.blotSlot qs) d}
    (h : hx.Stencil hy hz φ f) {e} (le : d ≤ e) :
    hx.Stencil hy hz φ (f.relax le) :=
  fun {_} i j =>
    let ⟨_,t,p⟩ := h i j
    ⟨_,t.relax le le le_rfl,p.relax _⟩

lemma Stencil.impression {f : hx.Seal hy W.north a b l t} {P}
    (h : hx.Stencil hy hz (ps := hx.sheet (W.north.capDur a l))
      (qs := hy.sheet (W.north.capDur b t)) φ f)
    (s : hx.Seals hy W.north a b l t (fun _ => m) f)
    (i : hx.Reach hz L (W.north.capDur a l)) (j : hy.Reach hz L (W.north.capDur b t)) :
    hx.Impression hy hz m φ a b P L l t :=
  let ⟨_,t,p⟩ := h i j
  ⟨i,j,_,_,s,t.relax_right (le_add_of_nonneg_right P.2),p.relax _⟩

lemma Impression.transfer (h : hx.Impression hy hz m φ a a 0 L l l)
    (le : a ≤ b) (tl : t ≤ l) (e : W.north.capDur b t ≤ W.north.capDur a l)
    (j : hy.Reach hz L (W.north.capDur b t)) :
    hx.Impression hy hz m φ a b 0 L l t := by
  simpa using h.comp (Impression.tr (P := 0) le tl e j)

section
variable {x y : Wrd Unit}
variable {tx : p.Lays (fun _ => X.tag x)} {ty : p.Lays (fun _ => X.tag y)}
variable {m : Pen C (X.tag x) (X.tag y)} {φ : Signal (X.tag x) (X.tag y)}

/-- Unary arch generator, assuming its same-marker formulas.
The profile is the normalized pin matrix. -/
lemma column_pin [Nonempty W.α] (lt : X.star ≤ Z.star)
    (w : W.Depth → p.FaceOp (fun _ => x) (fun _ => y))
    (has : ∀ u, W.station.Has (tx.sheet u) 0 (w u))
    (key : ∀ u i, (w u i).Single ((Gate.arch p.root (W.span u)).key i))
    (mat : ∀ u i ℓ g, (w u i).mat ℓ (g ∘ W.k i) =
      (Ribbon.normalize (X.tag x) (X.tag y)).symm φ ℓ g)
    (onR : ∀ a k l (h : W.north.get a = -k),
      tx.OnR ty W.north l l h h (fun _ => m)
        (tx.frostR ty W.north a (l-k) (w (l-k)))) :
    tx.Column ty hz m φ := by
  intro a
  filter_upwards [eventually_ge_atTop a] with b ab
  refine ⟨_, .zero, fun L => ?_⟩
  filter_upwards [ty.eventually_reach hz lt b L] with t j
  filter_upwards [eventually_ge_atTop t, tx.eventually_reach hz lt a L,
    (W.north.capDur_tendsto a).eventually (eventually_ge_atTop (W.north.capDur b t))]
    with l tl i e
  refine Impression.transfer ?_ ab tl e j
  let u := W.north.capDur a l
  have st : tx.Stencil ty hz (ps := tx.sheet u) (qs := ty.sheet u) φ
      (tx.frostSat ty W.north u (w u)) :=
    stencil_single (has u) (key u) (fun _ L s => tx.pin_prints hz W.north L s lt _) (mat u)
  have le : 0 ≤ tx.gain ty a a := tx.gain_self le_rfl
  exact (st.relax le).impression (onR _ _ _ (W.north.fromCap_eq a)) i i

end
end Pose.Lays
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

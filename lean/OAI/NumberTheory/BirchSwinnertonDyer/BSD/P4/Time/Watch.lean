module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Pattern

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
open P2 P3.Vol BSD.Bound

variable {C : Context} {W : WX C}
variable {X Y : Daylit W} {d b c : W.T} {R S : W.arch.Cat}


variable {x y : W.I}

@[no_expose] def tick (X : Daylit W) (x : W.I) : X ⟶ X :=
  Pattern.lift (fun (p : Sunlit X ∧ Marked X x) {_ _} r i => (p.1.crt.dial p.2 r i).tick)

@[no_expose] def xp (X : Daylit W) (x : W.I) (a : ℝ) : X ⟶ X :=
  Pattern.lift (fun (p : Sunlit X ∧ Marked X x) {_ _} r i => (p.1.crt.dial p.2 r i).xp a)

@[no_expose] def stripe (X : Daylit W) (x y : W.I) (g : W.α → Ticks) : X ⟶ X :=
  Pattern.lift (fun (p : Sunlit X ∧ Watches X x y) {_ _} r i =>
    (p.1.crt.pane p.2.xmark p.2.ymark r i).stripe (g i))

namespace Sunlit

variable (h : Sunlit X) (k : Sunlit Y)

include h

abbrev dial (m : Marked X x) (r : Sample X d R) (i : W.α) :=
  h.crt.dial m r i

abbrev pane (m : Watches X x y) (r : Sample X d R) (i : W.α) :=
  h.crt.pane m.xmark m.ymark r i

lemma ext_see {f g : X ⟶ X}
    (e : ∀ {d R} (r : Sample X d R) i, r.see i f = r.see i g) : f = g :=
  Time.ext_see h.pm e

lemma see_tint {a : W.α → ℝ} (ha : Moderate W.b.u a) (r : Sample X d R) (i : W.α) :
    r.see i (tint X a) = a i • 1 :=
  Time.see_tint h.light h.pm ha r i

section
variable (m : Marked X x)

lemma supported (r : Sample X d R) (i : W.α) (U : Zone) :
    (h.dial m r i).p U ∈ supportAlg W i R :=
  r.supported i _

lemma see_tick (r : Sample X d R) (i : W.α) :
    r.see i (tick X x) = (h.dial m r i).tick :=
  Pattern.lift_seen h.light h.pm
    (fun (p : Sunlit X ∧ Marked X x) {_ _} r i => (p.1.dial p.2 r i).tick) ⟨h,m⟩
    { supported := fun r i =>
        (h.runs m r i).tick_mem _ (support_closed W i _) (h.supported m r i)
      weight := fun r =>
        let ⟨_,l,b⟩ := h.around m r
        ((h.weighed m r).estimates b).tick l.moderate
      compatible := fun r s i u =>
        (h.crt.dial_rise m r s i u).tick (h.runs m r i) (h.runs m s i) } r i

lemma see_xp (r : Sample X d R) (i : W.α) (a : ℝ) :
    r.see i (xp X x a) = (h.dial m r i).xp a :=
  Pattern.lift_seen h.light h.pm
    (fun (p : Sunlit X ∧ Marked X x) {_ _} r i => (p.1.dial p.2 r i).xp a) ⟨h,m⟩
    { supported := fun r i =>
        (h.runs m r i).xp_mem _ (support_closed W i _) (h.supported m r i) a
      weight := fun r =>
        let ⟨_,l,b⟩ := h.around m r
        ((h.weighed m r).estimates b).xp l.poly a
      compatible := fun r s i u =>
        (h.crt.dial_rise m r s i u).xp (h.runs m r i) (h.runs m s i) a } r i

include m

@[reassoc] lemma xp_neg (a : ℝ) : xp X x a ≫ xp X x (-a) = 𝟙 _ := by
  refine h.ext_see (fun r i => ?_)
  rw [r.see_comp,r.see_id,h.see_xp m,h.see_xp m]
  simpa only [neg_neg] using (h.runs m r i).xp_neg (-a)

variable (n : Marked Y x)
include k n

@[reassoc] lemma tick_natural (f : X ⟶ Y) : tick X x ≫ f = f ≫ tick Y x := by
  refine natural_shot h.pm k.pm f (fun r s i => ?_)
  rw [h.see_tick m,k.see_tick n]
  exact (h.crt.dial_hom k.crt m n r s i f).tick (h.runs m r i) (k.runs n s i)

@[reassoc] lemma xp_natural (a : ℝ) (f : X ⟶ Y) : xp X x a ≫ f = f ≫ xp Y x a := by
  refine natural_shot h.pm k.pm f (fun r s i => ?_)
  rw [h.see_xp m,k.see_xp n]
  exact (h.crt.dial_hom k.crt m n r s i f).xp (h.runs m r i) (k.runs n s i) a

lemma tick_sat (f : Sat X Y c) :
    f.prepend (tick X x) = f.append (tick Y x) := by
  refine natural_shot_sat h.pm k.pm f (fun r s i => ?_)
  rw [h.see_tick m,k.see_tick n]
  exact (h.crt.dial_sat k.crt m n r s i f le_rfl).tick (h.runs m r i) (k.runs n s i)

lemma xp_sat (a : ℝ) (f : Sat X Y c) :
    f.prepend (xp X x a) = f.append (xp Y x a) := by
  refine natural_shot_sat h.pm k.pm f (fun r s i => ?_)
  rw [h.see_xp m,k.see_xp n]
  exact (h.crt.dial_sat k.crt m n r s i f le_rfl).xp (h.runs m r i) (k.runs n s i) a

end

variable {g : W.α → Ticks}

section
variable (m : Watches X x y) (n : Watches Y x y) (hg : Ticks.Allowed W.b.u g)

lemma pane_rise (r : Sample X d R) (s : Sample X b S) (i : W.α) (u : d ⟶ b) :
    (h.pane m r i).Through (h.pane m s i) (r.shot s i ((Γ X).map u)) :=
  .of (h.crt.dial_rise m.xmark r s i u) (h.crt.dial_rise m.ymark r s i u)

lemma pane_hom (r : Sample X d R) (s : Sample Y d S) (i : W.α) (f : X ⟶ Y) :
    (h.pane m r i).Through (k.pane n s i) (r.shot s i ((Γmap f).app d)) :=
  .of (h.crt.dial_hom k.crt m.xmark n.xmark r s i f) (h.crt.dial_hom k.crt m.ymark n.ymark r s i f)

lemma pane_sat (r : Sample X d R) (s : Sample Y b S) (i : W.α)
    (f : Sat X Y c) (le : d+c ≤ b) :
    (h.pane m r i).Through (k.pane n s i) (r.shot s i (f.Γ.app d b le)) :=
  .of (h.crt.dial_sat k.crt m.xmark n.xmark r s i f le)
    (h.crt.dial_sat k.crt m.ymark n.ymark r s i f le)

include hg

lemma see_stripe (r : Sample X d R) (i : W.α) :
    r.see i (stripe X x y g) = (h.pane m r i).stripe (g i) :=
  Pattern.lift_seen h.light h.pm
    (fun (p : Sunlit X ∧ Watches X x y) {_ _} r i => (p.1.pane p.2 r i).stripe (g i)) ⟨h,m⟩
    { supported := fun r i =>
        (h.resolves m r i).stripe_mem _ (support_closed W i _)
          (h.supported m.xmark r i) (h.supported m.ymark r i) _
      weight := fun r => (h.controlled m r).stripe hg
      compatible := fun r s i u =>
        (h.pane_rise m r s i u).stripe (h.resolves m r i) (h.resolves m s i) _ } r i

include m k n

@[reassoc] lemma stripe_natural (f : X ⟶ Y) :
    stripe X x y g ≫ f = f ≫ stripe Y x y g := by
  refine natural_shot h.pm k.pm f (fun r s i => ?_)
  rw [h.see_stripe m hg,k.see_stripe n hg]
  exact (h.pane_hom k m n r s i f).stripe (h.resolves m r i) (k.resolves n s i) _

lemma stripe_sat (f : Sat X Y c) :
    f.prepend (stripe X x y g) = f.append (stripe Y x y g) := by
  refine natural_shot_sat h.pm k.pm f (fun r s i => ?_)
  rw [h.see_stripe m hg,k.see_stripe n hg]
  exact (h.pane_sat k m n r s i f le_rfl).stripe (h.resolves m r i) (k.resolves n s i) _

end

/-! ### Transactions -/

variable {V : WX C} {Z : Daylit V} {x' y' : V.I}
  {K : W.arch.Cat ⥤ V.arch.Cat} [K.Additive] {τ : TMap W.T V.T}
  {ι : V.α → W.α} (l : Sunlit Z) (G : Txn (Obj.change K) τ X Z)
  (lit : W.arch.Illuminates V.arch ι K)
  (rays : τ.Rays W.rays V.rays)
  (sx : Sync τ ι x x') (sy : Sync τ ι y y')

include sx

include sy in
lemma pane_beam (m : Watches X x y) (n : Watches Z x' y')
    (r : Sample X d R) {j : V.α} (a : Beam ι K j) :
    (h.pane m r (ι j)).Through (l.pane n (r.txn G) j) (a.atObj R) :=
  .of (h.crt.dial_beam G l.crt m.xmark n.xmark sx r a)
    (h.crt.dial_beam G l.crt m.ymark n.ymark sy r a)

include lit rays l

lemma tick_txn (m : Marked X x) (n : Marked Z x') :
    G.NatRel G (tick X x) (tick Z x') := by
  refine txn_of_beam G lit rays h.pm l.pm (fun r j a => ?_)
  rw [h.see_tick m,l.see_tick n]
  exact (h.crt.dial_beam G l.crt m n sx r a).tick (h.runs m r _) (l.runs n _ _)

lemma xp_txn (m : Marked X x) (n : Marked Z x') (v : ℝ) :
    G.NatRel G (xp X x v) (xp Z x' v) := by
  refine txn_of_beam G lit rays h.pm l.pm (fun r j a => ?_)
  rw [h.see_xp m,l.see_xp n]
  exact (h.crt.dial_beam G l.crt m n sx r a).xp (h.runs m r _) (l.runs n _ _) v

include sy

lemma stripe_txn (m : Watches X x y) (n : Watches Z x' y')
    (hg : Ticks.Allowed W.b.u g) (hg' : Ticks.Allowed V.b.u (g ∘ ι)) :
    G.NatRel G (stripe X x y g) (stripe Z x' y' (g ∘ ι)) := by
  refine txn_of_beam G lit rays h.pm l.pm (fun r j a => ?_)
  rw [h.see_stripe m hg,l.see_stripe n hg']
  exact (h.pane_beam l G sx sy m n r a).stripe (h.resolves m r _) (l.resolves n _ _) _

end Sunlit

namespace Sunlit
variable (h : Sunlit X) (m : Watches X x y)
  {g : W.α → Ticks} (hg : Ticks.Allowed W.b.u g)

include hg in
lemma stripe_law (r : Sample X d R) (i : W.α) :
    (h.pane m r i).Law (fun _ _ => True) (r.see i (stripe X x y g))
      (fun s t => lamp (s-t ∈ (g i).stripe)) := by
  rw [h.see_stripe m hg]
  exact ((h.resolves m r i).has _).law

lemma covered (e : Crossing W) (k : QSlot.Killed X e.cut)
    (m : Watches X e.x e.y) (r : Sample X d R) (i : W.α) :
    (h.pane m r i).Covers (e.when i) :=
  h.covers e k _ _ r i

include h hg in
lemma stripe_constant (e : Crossing W) (k : QSlot.Killed X e.cut)
    (m : Watches X e.x e.y)
    {a : W.α → ℝ} (ha : Moderate W.b.u a)
    (eq : ∀ i t, t ∈ (e.p i).times → lamp (t ∈ (g i).stripe) = a i) :
    stripe X e.x e.y g = tint X a := by
  refine h.ext_see (fun r i => ?_)
  rw [h.see_tint ha]
  exact ((h.stripe_law m hg r i).restricts (h.covered e k m r i)).eq_const
    (fun _ _ => eq i _)

include h hg in
lemma stripe_void (e : Crossing W) (k : QSlot.Killed X e.cut)
    (m : Watches X e.x e.y)
    (empty : ∀ i t, t ∈ (e.p i).times → t ∉ (g i).stripe) :
    stripe X e.x e.y g = 0 :=
  (h.stripe_constant hg e k m (.const _ 0) (fun i t hn => by simp [lamp, empty i t hn])).trans
    (tint_zero h.light h.pm)

include h hg in
lemma stripe_full (e : Crossing W) (k : QSlot.Killed X e.cut)
    (m : Watches X e.x e.y)
    (full : ∀ i t, t ∈ (e.p i).times → t ∈ (g i).stripe) :
    stripe X e.x e.y g = 𝟙 _ :=
  (h.stripe_constant hg e k m (.const _ 1) (fun i t hn => by simp [lamp, full i t hn])).trans
    (tint_one h.light h.pm)

include h hg m in
@[reassoc] lemma stripe_idem : stripe X x y g ≫ stripe X x y g = stripe X x y g := by
  refine h.ext_see (fun r i => ?_)
  rw [r.see_comp]
  have w := h.stripe_law m hg r i
  refine (w.mul w).eq w (fun s t _ => ?_)
  dsimp [lamp]; split <;> simp

lemma xps_law (r : Sample X d R) (i : W.α) (g : Ticks) (a : ℝ) :
    (h.pane m r i).Law (fun _ _ => True) ((h.pane m r i).xps g a)
      (fun s t => Real.exp (a * g.round (s-t))) :=
  ((h.resolves m r i).has g).xps (h.bounded m.xmark r i) (h.bounded m.ymark r i) a

lemma xp_error {I : Type*} (ι : I → W.α) {grid : I → Ticks}
    (ok : Ticks.Allowed (W.b.u ∘ ι) grid)
    (gh : ∀ i, (grid i).h ≤ 1) (r : Sample X d R) (a : ℝ) :
    Weight (W.b.u ∘ ι) (fun i => Real.log (grid i).h) (fun i =>
      (r.see (ι i) (xp X y (-a) ≫ xp X x a) - (h.pane m r (ι i)).xps (grid i) a).coeHom) := by
  simp only [r.see_comp,h.see_xp m.xmark,h.see_xp m.ymark]
  obtain ⟨_,la,u⟩ := h.around m.xmark r
  obtain ⟨_,lb,v⟩ := h.around m.ymark r
  exact ((h.controlled m r).reindex ι).xps (la.poly.comp ι) (fun i => u _)
    (lb.poly.comp ι) (fun i => v _) a ok gh

lemma tick_eq (e : Crossing W) (k : QSlot.Killed X e.cut)
    (m : Watches X e.x e.y)
    (r : Sample X d R) (i : W.α) (g : Ticks)
    (times : (e.p i).times ⊆ Set.Ico g.o (g.o + g.h)) :
    r.see i (tick X e.x - tick X e.y) =
      g.o • 1 + g.h • ((h.pane m r i).bits g).time := by
  rw [r.see_sub,h.see_tick m.xmark,h.see_tick m.ymark]
  exact (h.controlled m r).time_eq i (h.bounded m.xmark r i) (h.bounded m.ymark r i) g
    ((h.covered e k m r i).mono fun _ _ t => times t)

end Sunlit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

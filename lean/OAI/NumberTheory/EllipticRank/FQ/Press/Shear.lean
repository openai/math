module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Tempo
public import OAI.NumberTheory.EllipticRank.FQ.Press.Mirror

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye) {x y : Bed z} {v : Mode z}

@[internal] def Link.inl (x y : Bed z) : Link x (x.prod y) :=
  .pair (.refl x) 0

namespace Song

/-- One-way separation. -/
theorem triangle {t : Song (x.prod y) v} {u : Song y v} (hx : x.Ready)
    (h : t.Good) (k : u.Good) :
    (t.pull (.inl x y)).price ω + u.price ω ≤ (t + u.pull (.snd x y)).price ω := by
  obtain ⟨B,mb,b⟩ := h.bounded
  obtain ⟨H,mh,c⟩ := k.ready.bounds
  obtain ⟨d,l,md,f⟩ : ∃ d, 0 ≤ d ∧ z.G.Mod d ∧ B ≤ -H+d :=
    ⟨max (B+H) 0,by trop⟩
  have a := (((h.pull (.inl x y) hx).record ω).prod ((k.late md).record ω)).stitch
    ((h.add (k.pull (.snd x y) h.ready)).record ω)
    ((hx.sound.zero ω (cold z)).prod (k.ready.sound.step ω (cold z) md))
    (by
      std_named [a := h.clear] with b c l f
      intro w hw
      apply hw.db.merge
      exact Slab.wall u a.1 b c l f)
  rw [gross_late ω k md] at a
  unfold price
  rw [gross_zero_prod ω hx k.ready]
  linarith only [a]

theorem restrict {t : Song (x.prod y) v} (hx : x.Ready) (hy : y.Ready) (h : t.Good) :
    (t.pull (.inl x y)).price ω ≤ t.price ω := by
  have a := triangle ω hx h (good_zero hy v)
  rwa [price_zero,add_zero,
    show t + pull 0 (.snd x y) = t from by standardize; simp] at a

/-- Fresh shear DPI. Use `Slab.push`: `y-fx` cold-read cost paid for by
the shift earlier (sink bound and translation formula). -/
theorem augment {f : Link x y} (s : f.Sink ω) {t : Song y v} (h : t.Good) :
    (t.pull f.twist).price ω ≤ t.price ω := by
  obtain ⟨B,mb,b⟩ := h.bounded
  obtain ⟨H,mh,c⟩ := s.source.bounds
  obtain ⟨K,mk,k⟩ := s.target.bounds
  obtain ⟨d,l,md,g⟩ : ∃ d, 0 ≤ d ∧ z.G.Mod d ∧ max K B + -d ≤ -H :=
    ⟨max (max K B + H) 0,by trop⟩
  have j := s.source.prod s.target
  have a := ((h.pull f.twist j).record ω).stitch
    (((good_zero s.source v).record ω).prod ((h.late md.neg).record ω))
    (f.mix.scaled ω j.sound md l)
    (by
      std_named [a := h.clear, t' := s.timely] with b c k g
      intro w hw
      apply hw.db.merge
      exact Slab.push a.1 b c k t' g)
  rw [gross_late ω h md.neg, Scale.res_neg] at a
  have b := mul_le_mul_of_nonneg_left s.bound (show 0 ≤ z.G.res d by rtrop)
  unfold price
  rw [gross_zero_prod ω s.source s.target]
  linarith only [a,b]

/-- Specialize to get direct substitution, sign irrelevant. -/
theorem dpi {f : Link x y} (s : f.Sink ω) {t : Song y v} (h : t.Good) :
    (t.pull f).price ω ≤ t.price ω := by
  have k := h.pull f.twist (s.source.prod s.target)
  refine le_trans ?_ ((restrict ω s.source s.target k).trans (augment ω s h))
  refine (h.pull f s.source).mono ω (k.pull (.inl x y) s.source) ?_
  std_named [a := h.clear]
  rw [Test.pull_pull]
  have e : (x.twist y f) ∘ (AddMonoidHom.id _).prod 0 = - (f : x.A → y.A) := by
    funext p; exact zero_sub _
  erw [e]
  simpa only [neg_neg] using a.1.neg (le_refl (t.pull (- (f : x.A → y.A))))

end Song

@[internal] def Link.tern (f g h : Link x y) : Link x y := ★(f - g + h)

namespace Song

/-- Three-input DPI; enough for both shear signs. -/
theorem tern {f g h : Link x y} (sf : f.Sink ω) (sg : g.Sink ω) (sh : h.Sink ω)
    (hy : y.Mirror ω) {t : Song y v} (ht : t.Good) :
    (t.pull (f.tern g h)).price ω ≤ t.price ω := by
  have m := hy.prod hy
  have a := ht.pull (Link.refl y).twist m.ready
  have b := a.pull (Link.refl (y.prod y)).twist (m.ready.prod m.ready)
  have s := (sh.pair sg).pair ((Link.sink_zero sf.source hy.ready).pair sf)
  have p := (dpi ω s b).trans ((augment ω m a).trans (augment ω hy ht))
  convert p using 2
  standardize
  rw [Test.pull_pull,Test.pull_pull]
  apply congrArg
  funext i
  change f i - g i + h i = (f i - g i) - (0 - h i)
  rw [zero_sub,sub_neg_eq_add]

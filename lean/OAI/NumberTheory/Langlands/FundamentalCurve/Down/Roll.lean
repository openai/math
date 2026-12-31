module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Recital
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CamBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortCriterion
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish

/-! Every rendering is horizontal; renders at seats. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}

variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M i.w)}
    {g : AF G (Clear U R)} {X₀ : G} {x₀ : S.M X₀} {o : Lens g X₀ (i.w.eval X)}
    {ink : Pigment G} {ink' : Pigment (Raw U R)}
    {d : Display r S D X g}

variable {oc : On j (a.atIndex i) e} {z : Iris i S g B Λ J}
    {A : Diagram J T.B} {u : z.Spots r A}

open Track

namespace Concert
variable (h : Concert p s c k ρ oc μ d x₀ o ink ink' z)
  (ht : t.Offer k ρ)
include h ht

private theorem total {P a} {y : S.M a} {i : Lens g a P}
    {x : r.Visit P} (hx : d.reads t y i x) :
    x.bundle.deg = S.d t.hit y ⊤ := by
  have w := (h.plays ht).degree hx ⊤ ⊤ (by simp)
  rwa [Bundle.d_top,EReal.coe_eq_coe_iff] at w

private theorem short {P P' P'' a b c₁}
    {j : S.M a} {k : S.M b} {l : S.M c₁}
    {i : Lens g a P} {i' : Lens g b P'} {i'' : Lens g c₁ P''}
    {x : r.Visit P} {x' : r.Visit P'} {x'' : r.Visit P''}
    {u v m n}
    (hx : d.reads t j i x) (hx' : d.reads t k i' x') (hx'' : d.reads t l i'' x'')
    (sub : S.Sub S.tr j k m) (qu : S.Qu S.tr k l n) (seq : ShortExactA m n)
    (hu : x.send x' u = (amber U R).map (i.send i' m))
    (hv : x'.send x'' v = (amber U R).map (i'.send i'' n)) :
    s.target.short u v := by
  apply (Bundle.short_iff_degree x.bundle x'.bundle x''.bundle _ _).mpr
  refine ⟨?_,?_,?_⟩
  · have seq₁ : ShortExactA (i.send i' m) (i'.send i'' n) :=
      (h.tight.exact seq).of_iso i.i i'.i i''.i (by simp [Lens.send]) (by simp [Lens.send])
    have seq₂ : ShortExactA (x.send x' u) (x'.send x'' v) := by
      rw [hu,hv]
      exact amber_exact U R seq₁
    change ShortExactA (T.gen.map u) (T.gen.map v)
    apply r.tight.faithful_one.of_map_shortExact
    exact seq₂.of_iso x.lens.i.symm x'.lens.i.symm x''.lens.i.symm
      (by simp [Cam.send,Lens.send]) (by simp [Cam.send,Lens.send])
  · rw [h.total ht hx, ← (sub.all _).degree]
    apply (h.plays ht).degree hx'
    change x'.lens.cut (T.gen.map u).range = _
    rw [Lens.cut_range x.lens _ r.tight.exact,Lens.cut_range i _ h.tight.exact,
      (amber_exact U R).sub_range,← hu]
    rfl
  · rw [h.total ht hx,h.total ht hx',h.total ht hx'',(qu.all _).degree,
      ← seq.exact.range,(sub.all _).degree]

omit h ht [Serre.Available] [Division] [TorsionData] [Code.Phases] in
private theorem send_neg {C D : Ac} {X Y : C} {X' Y' : D} {F : AF C D}
    (x : Lens F X X') (y : Lens F Y Y') (f : Mor X Y) :
    x.send y (-f) = -(x.send y f) := by
  simp [Lens.send]

private theorem sketch_render (hr : z.Render d t u) :
    Sketches s.target A where
  id W := by
    apply (cam (u W)).send_injective (cam (u W)) r.tight
    rw [hr.arr,h.sketch.id,AF.map_aid,AF.map_aid,Cam.send_aid]
  comp {W V U} f g := by
    apply (cam (u W)).send_injective (cam (u U)) r.tight
    rw [Cam.send_seq _ (cam (u V)),hr.arr,hr.arr,hr.arr,h.sketch.comp,AF.map_seq,AF.map_seq]
  add {W V} f g := by
    apply (cam (u W)).send_injective (cam (u V)) r.tight
    rw [hr.arr,Cam.send_add,hr.arr,hr.arr,h.sketch.add,AF.map_add,AF.map_add]
  scalar W a := by
    apply (cam (u W)).send_injective (cam (u W)) r.tight
    rw [hr.arr,h.harmony,h.sketch.scalar]
    exact h.transfer ..
  short W q := by
    refine h.short ht (hr.reads W) ((h.plays ht).plus (hr.reads _) (hr.reads _))
      (hr.reads _) (z.table.sub W q) (z.table.qu _ q) (h.sketch.short W q) ?_ ?_
    · unfold pinc i₀ i₁
      rw [Cam.send_lift,Lens.send_lift,hr.arr,hr.arr,plain_send,plain_send]
      rw [← AF.bipIso_lift,amber_bip,IsoA.refl_hom]
      exact Mor.seq_aid _
    · unfold pquo i₀ i₁
      have neg (W V) (f) :
          (cam (u W)).send (cam (u V)) (-f) = -((cam (u W)).send (cam (u V)) f) := by
        rw [Cam.send,AF.map_neg,send_neg]; rfl
      rw [Cam.send_desc,Lens.send_desc,neg,hr.arr,hr.arr,plain_send,plain_send,AF.map_neg]
      rw [← AF.map_neg,← AF.bipIso_desc,amber_bip,IsoA.refl_inv]
      exact Mor.aid_seq _

omit h ht [Division] [TorsionData] [Code.Phases] [T.Full] in
theorem rank {Q} (x : r.Spot Q B) : brank Q = len _ B :=
  (cam x).rank_eq r.tight

variable [Division.Laws]

theorem horizontal (hr : z.Render d t u) : s.Horizontal A :=
  ⟨(h.sketch_render ht hr).pencil,(rank (z.base u)).symm ▸ h.pos⟩

omit [Division.Laws] in
private theorem roll :
    ∃ (seat : ∀ W, Seat D t.fee (g (z.Y W))),
      ∀ ζ, Paced U ζ → ∀ t', t.Slide t' ζ → t'.Offer k ρ →
        ∃ A, ∃ u : z.Spots r A, z.Render d t' u ∧
          ∀ W, r.Fit p ((seat W).a.run ζ) (cam (u W)) := by
  choose seat hs using fun W => h.seat ht (z.table.m W) (plainLens g _)
  refine ⟨seat, ?_⟩
  intro ζ hz t' slide ht'
  choose q fits reads using fun W => hs W ζ hz t' ht' slide
  choose arrow ha using fun W V (f : Division.Arrow W V) =>
    (h.plays ht').lift (reads W) (reads V) _ ((z.table.sec f).all _)
  let A : Diagram J T.B := { obj := fun W => (q W).obj, map := arrow _ _ }
  refine ⟨A, fun W => (q W).lens.i, ⟨reads, ?_⟩, fits⟩
  intro W V f
  have e := ha W V f
  rw [plain_send] at e
  exact e

theorem seats :
    ∃ S : Seats D t.fee J B,
      ∀ ζ, Paced U ζ → ∀ t', t.Slide t' ζ → t'.Offer k ρ →
        ∃ A z, S.Seated p ζ z ∧ View r p s c i t' j μ A (S.base z) := by
  obtain ⟨seat,hs⟩ := h.roll ht
  refine ⟨⟨z.Y.post g,z.center.i,seat⟩,?_⟩
  intro ζ hz t' slide ht'
  obtain ⟨A,u,hr,fits⟩ := hs ζ hz t' slide ht'
  exact ⟨A,u, ⟨fits,hr.arr⟩, h.view ht' hr (h.horizontal ht' hr)⟩

/-- By uniqueness at base and Crossing, every view comes from a render. -/
theorem render {x} (v : View r p s c i t j μ A x) :
    ∃ u : z.Spots r A, z.Render d t u ∧ x = z.base u := by
  obtain ⟨seat,hs⟩ := h.roll ht
  obtain ⟨A',u',hr,-⟩ := hs none trivial _ (fun _ => rfl) ht
  have v' := h.view ht hr (h.horizontal ht hr)
  obtain ⟨e,eq⟩ := h.unique ht v.exposed v'.exposed
  have mono : (r.anchor j (z.base u')).Monic :=
    (z.base u').hom_monic.seq (((amber_exact U R).map_monic oc.monic).seq (amberLens X _).i.hom_monic)
  obtain ⟨w,nat,rfl⟩ := h.crossings.align v.horiz v'.horiz v.beacon v'.beacon mono e (by
    rw [anchor,anchor,← Mor.seq_assoc,eq]
    rfl)
  let u : z.Spots r A := fun W => r.trace.pre (u' W) (w W)
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro W
    refine (h.plays ht).iso (c := cam (u' W)) (w W).symm (hr.reads W) ?_
    rw [Lens.send_aid,AF.map_aid]
    exact back_traces ..
  · intro W V f
    have he : A.map f = (w W).hom ≫ₐ A'.map f ≫ₐ (w V).inv := by
      rw [← Mor.seq_assoc,← nat trivial trivial,Mor.seq_assoc,(w V).hom_inv,Mor.seq_aid]
    rw [he,Cam.send_seq _ (cam (u' W)),Cam.send_seq _ (cam (u' V)),
      pre_traces, back_traces, Mor.seq_aid,Mor.aid_seq,hr.arr]
  · rw [eq]
    exact IsoA.ext (Mor.seq_assoc ((fiber r.g).map (w 0).hom) (u' 0).hom
      ((amber U R).map z.center.i.hom)).symm

end Concert
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Masks align the visible width cuts with observations at the base. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}

variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M i.w)}
    {g : AF G (Clear U R)} {X₀ : G} {x₀ : S.M X₀} {o : Lens g X₀ (i.w.eval X)}
    {ink : Pigment G} {ink' : Pigment (Raw U R)}
    {d : Display r S D X g}

variable {oc : On j (a.atIndex i) e} {z : Iris i S g B Λ J}
    {A : Diagram J T.B} {u : z.Spots r A}

open Track

namespace Iris
omit [TorsionData] [Code.Phases] [Nonempty N]

variable {W V : Width J}

omit [T.Full] in
private theorem Honors.generic (hu : z.Honors u)
    (f : Division.Arrow W V) (hf : (z.Y.map f).IsIso) :
    (T.gen.map (A.map f)).IsIso := by
  apply r.tight.faithful_one.of_map_isIso
  change ((fiber r.g).map _).IsIso
  apply Mor.IsIso.of_seq_left _ (u V).hom_isIso
  rw [(sends_iff ..).mp (hu f)]
  exact (u W).hom_isIso.seq (AF.map_isIso _ (AF.map_isIso _ hf))

omit [T.Full] in
private theorem follows (masked : z.Masked W) :
    ∃ e : IsoA (z.Y W) (z.Y 0), ∀ {A : Diagram J T.B} (u : z.Spots r A),
      z.Honors u → ∃ m : Spec.Mask A W,
        (cam (u W)).lens.send (cam (u 0)).lens m.iso.hom =
          (amber U R).map (g.map e.hom) := by
  rcases masked with ⟨f,hf⟩|⟨f,hf⟩
  · exact ⟨hf.iso, fun u hu => ⟨⟨(hu.generic _ hf).iso, .inl ⟨f,rfl⟩⟩,hu f⟩⟩
  refine ⟨hf.iso.symm, ?_⟩
  intro A u hu
  let i := (hu.generic _ hf).iso
  let j := (amber U R).iso (g.iso hf.iso)
  refine ⟨⟨i.symm, .inr ⟨f,rfl⟩⟩,?_⟩
  have hj : (cam (u 0)).lens.send (cam (u W)).lens i.hom = j.hom := hu f
  change (cam (u W)).lens.send (cam (u 0)).lens i.inv = j.inv
  apply j.hom_monic.cancel.mp
  rw [j.inv_hom, ← hj, ← Lens.send_seq,i.inv_hom,Lens.send_aid]

theorem mask_align (masked : z.Masked W) :
    ∃ w : Lens g (z.Y W) B, ∀ {A : Diagram J T.B} (u : z.Spots r A),
      z.Honors u → ∃ m : Spec.Mask A W, ∀ t,
        r.trace.point (z.base u) (m.gt t) =
          (cam (focus (u W) w)).lens.cut ((Bundle.hn (A W)).gt t) := by
  obtain ⟨e,he⟩ := follows (r := r) masked
  let w : Lens g (z.Y W) B := ⟨(g.iso e).trans z.center.i⟩
  refine ⟨w,?_⟩
  intro A u hu
  obtain ⟨m,hm⟩ := he u hu
  refine ⟨m, fun t => ?_⟩
  change (cam (focus (u 0) z.center)).lens.cut (m.iso.hom.push _) = _
  rw [cut_focus,Lens.cut_push (cam (u W)).lens _ r.tight.exact,
    hm, ← Mor.seq_push, ← AF.map_seq,cut_focus]
  rfl

end Iris

namespace Concert

variable (h : Concert p s c k ρ oc μ d x₀ o ink ink' z)

include h in
theorem glint [Division.Laws] (ht : t.Offer k ρ)
    {x} (v : View r p s c i t j μ A x)
    {t' A' x'} (v' : View r p s c i t' j μ A' x')
    (ht' : t'.Offer k ρ) (duo : t.Duo k t') :
    Glint r a i t μ e A A' x x' := by
  obtain ⟨u,hr,rfl⟩ := h.render ht v
  obtain ⟨u',hr',rfl⟩ := h.render ht' v'
  intro a₀ hit x hx q hq W
  obtain ⟨w,hw⟩ := Iris.mask_align (r := r) (h.mask x hx q hq)
  obtain ⟨m,hm⟩ := hw u hr.arr
  obtain ⟨m',hm'⟩ := hw u' hr'.arr
  have vis := h.visible ht ht' duo ((h.plays ht).focus_reads (hr.reads W) w)
    ((h.plays ht').focus_reads (hr'.reads W) w)
  refine ⟨m,m',vis.mono fun b hb => ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  rw [hm,hm',rank (z.base u)]
  intro eq
  refine ⟨(hb eq).1, fun clear => (hb eq).2 clear _ fun K => ?_⟩
  rw [show t.hit = _ from hit]
  exact h.cap a₀ x q b K

end Concert
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

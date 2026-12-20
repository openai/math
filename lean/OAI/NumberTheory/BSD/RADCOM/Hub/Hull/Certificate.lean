module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain

/-!
# Cut certificates to close anchors under intervals

`Display A B X Y g` uses only generic cut operations, regularity and
degree. It certifies that g is graph of an actual arrow of kernel sat X
and image sat Y, hence gives isomorphisms to the saturation bundle or
quotient in the mono/epi cases. Certificates exist conversely.
We prove an abstract covering criterion given enough certificates.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Arr OAI.NumberTheory.BSD.RADCOM.Log

variable (W : Coh)

structure Display (A B : W.C.Ob) (X Y g : W.G.Cut) : Prop where
  ker_reg : W.Reg A X
  im_reg : W.Reg B Y
  reg : W.Reg (A ⊞ B) g
  total : ((W.η.ob A).fst (W.η.ob B)).map g = (W.η.ob A).full
  single : ((W.η.ob A).inr (W.η.ob B)).comap g = ⊥
  ker : ((W.η.ob A).inl (W.η.ob B)).comap g = X
  im : ((W.η.ob A).snd (W.η.ob B)).map g = Y
  deg : W.deg (A ⊞ B) g = W.d A
  exact_deg : W.deg A X + W.deg B Y = W.d A

variable {W} [W.Strict] {A B : W.C.Ob} {X Y g : W.G.Cut}

namespace Display

omit [W.Strict] in
private theorem exact_deg_iff {f} (hf : f :ₒ A ⟶ B)
    (k : f.ker = W.sat A X) (y : (W.η.arr f).im = Y) :
    W.deg A X + W.deg B Y = W.d A ↔ f.im = W.sat B Y := by
  have e : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]
    exact W.charge.arr_add_ker f
  rw [← e, k, W.charge_sat, add_comm, add_left_inj]
  exact ⟨fun h ↦ (W.sat_eq_of_le (by wt) ((W.η.cut_imT f).trans y) h.le).symm,
    fun h ↦ by rw [h, W.charge_sat]⟩

theorem realize (h : W.Display A B X Y g) :
    ∃ f, (f :ₒ A ⟶ B) ∧ (W.η.arr f).graph = g ∧
      f.ker = W.sat A X ∧ f.im = W.sat B Y := by
  have p : (W.η.ob A).IsGraph (W.η.ob B) g :=
    ⟨by rw [← W.η.ob_plusT]; exact h.reg.le, h.total, h.single⟩
  obtain ⟨j,hj,rfl⟩ := p.exists_arr
  have r : W.Rational A B j :=
    ⟨h.ker_reg.bundle, h.im_reg.bundle, hj, h.reg⟩
  have i := r.pole_zero_iff.mp (by rw [pole, h.deg, sub_self])
  let f := W.lift A B j
  have hf : f :ₒ A ⟶ B := W.lift_on ..
  have e : W.η.arr f = j := i.eta_lift
  have y : (W.η.arr f).im = Y := by rw [e, im_via_graph, hj.src, hj.tgt, h.im]
  have k : f.ker = W.sat A X := by
    rw [← r.right.sat_ker hf, e, ker_via_graph, hj.src, hj.tgt, h.ker]
  exact ⟨f, hf, by rw [e], k, (exact_deg_iff hf k y).mp h.exact_deg⟩

theorem of_arr (x : W.Reg A X) (y : W.Reg B Y)
    {f} (hf : f :ₒ A ⟶ B) (k : f.ker = W.sat A X) (i : f.im = W.sat B Y) :
    W.Display A B X Y (W.η.arr f).graph := by
  have s := W.η.arr_on hf
  have ker : (W.η.arr f).ker = X := by rw [← W.η.cut_kerT, k, x.eta_sat]
  have im : (W.η.arr f).im = Y := by rw [← W.η.cut_imT, i, y.eta_sat]
  refine ⟨x,y,W.reg_graph hf x.bundle y.bundle,s.isGraph.total,s.isGraph.single,
    ?_, ?_, W.deg_graph hf y.bundle, (exact_deg_iff hf k im).mpr i⟩
  · rwa [ker_via_graph, s.src, s.tgt] at ker
  · rwa [im_via_graph, s.src, s.tgt] at im

theorem pre (x : W.Reg A X) : ∃ g, W.Display (W.pre A X) A ⊥ X g :=
  ⟨_, of_arr x.bundle_pre.reg_bot x (W.inc_on _ _)
    (by rw [x.bundle_pre.sat_bot]; exact W.mono_inc ..) x.im_inc⟩

theorem post (x : W.Reg A X) :
    ∃ g, W.Display A (W.post A X) X (W.η.ob (W.post A X)).full g :=
  ⟨_, of_arr x x.bundle_post.reg_full (W.proj_on _ _) x.ker_proj
    (by rw [W.sat_full, (W.epi_proj _ _).im, (W.proj_on _ _).tgt])⟩

end Display

namespace Anchors
variable {I : Type 1} (C : W.Anchors I)

/-- Witnesses of closure under regular intervals. -/
structure Framed (M : Expr I → Set W.G.Cut) : Prop where
  left {x X} : X ∈ M x → W.Reg (C.bun x) X →
    ∃ y, ∃ g ∈ M (y ⊞ x), W.Display (C.bun y) (C.bun x) ⊥ X g
  right {x X} : X ∈ M x → W.Reg (C.bun x) X →
    ∃ y, ∃ g ∈ M (x ⊞ y), W.Display (C.bun x) (C.bun y) X (C.top y) g

namespace Framed

variable {C} (h : C.Framed (fun x ↦ Set.Iic (C.top x)))

include h

theorem spans {x i p} (hi : i :ₒ A ⟶ C.bun x)
    (m : i.Mono) (s : W.Saturated (C.bun x) i.im)
    (hp : p :ₒ A ⟶ B) (e : p.Epi) (b : W.Bundle B) :
    ∃ z j, (j :ₒ C.bun z ⟶ B) ∧ j.Iso := by
  have rx := (C.bundle x).reg s.le
  obtain ⟨y, _, _, d⟩ := h.left rx.le rx
  obtain ⟨u, hu, _, ku, iu⟩ := d.realize
  rw [(C.bundle y).sat_bot] at ku
  -- Thus y is isomorphic to A.
  have a := iso_into (show u.Mono from ku) m (by wt) (iu.trans (s.sat_eq rfl))
  let q := p ⊚ u.into i
  have eq : q.Epi := e.comp a.epi (by wt)
  have hq : q :ₒ C.bun y ⟶ B := by unfold q; wt
  have ry := (C.bundle y).reg_ker hq.src
  obtain ⟨z, _, _, d⟩ := h.right ry.le ry
  obtain ⟨v, hv, _, kv, iv⟩ := d.realize
  have ev : v.Epi := iv.trans ((W.sat_full _).trans (by rw [hv.tgt]))
  exact ⟨z, q.outOf v, by wt, iso_outOf eq ev (by wt) ((kv.trans (b.sat_ker hq)).symm)⟩

end Framed
end Anchors

section

variable {V : Coh} [V.Strict] {I : Type 1}

namespace Anchors

/-- Positive fragment on a relation between marked cuts sufficient for
transfer of certificates. -/
structure Probe (C : W.Anchors I) (D : V.Anchors I)
    (R : Expr I → W.G.Cut → V.G.Cut → Prop) : Prop where
  top (x) : R x (C.top x) (D.top x)
  bot (x) : R x ⊥ ⊥
  map {x y X Y X' Y'} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : R x X X' → R y Y Y' →
    (C.arr f).map X = Y → (D.arr f).map X' = Y'
  comap {x y X Y X' Y'} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : R y Y Y' → R x X X' →
    (C.arr f).comap Y = X → (D.arr f).comap Y' = X'
  reg {x X X'} : R x X X' → W.Reg (C.bun x) X → V.Reg (D.bun x) X'
  deg {x X X'} : R x X X' → W.Reg (C.bun x) X →
    W.deg (C.bun x) X = V.deg (D.bun x) X'

namespace Probe
variable {C : W.Anchors I} {D : V.Anchors I}
  {R} (h : C.Probe D R)

include h

omit [W.Strict] [V.Strict] in
lemma d (x) : W.d (C.bun x) = V.d (D.bun x) := by
  rw [← W.deg_full, ← V.deg_full]
  exact h.deg (h.top x) (C.bundle x).reg_full

lemma display {x y X Y g X' Y' g'} (a : R x X X') (b : R y Y Y')
    (c : R (x ⊞ y) g g') (e : W.Display (C.bun x) (C.bun y) X Y g) :
    V.Display (D.bun x) (D.bun y) X' Y' g' := by
  have reg : W.Reg (C.bun (x ⊞ y)) g := (C.bun_plus x y).symm ▸ e.reg
  have p := h.map (.fst x y) c (h.top x)
  have q := h.comap (.inr x y) c (h.bot y)
  have k := h.comap (.inl x y) c a
  have i := h.map (.snd x y) c b
  simp only [arr_eq, Hom.eval_fst, Hom.eval_inr, Hom.eval_inl, Hom.eval_snd,
    ← C.host_eq, ← D.host_eq] at p q k i
  refine ⟨h.reg a e.ker_reg, h.reg b e.im_reg, ?_, p e.total, q e.single, k e.ker,
    i e.im, ?_, ?_⟩
  · rw [← D.bun_plus]
    exact h.reg c reg
  · rw [← D.bun_plus, ← h.deg c reg, C.bun_plus, e.deg, h.d]
  · rw [← h.deg a e.ker_reg, ← h.deg b e.im_reg, e.exact_deg, h.d]

end Probe
end Anchors

namespace Comparison
variable {C : W.Anchors I} {D : V.Anchors I}

structure Onto (P : Comparison C D) (M : Expr I → Set V.G.Cut) : Prop where
  mem {x X} : X ≤ C.top x → P.cut x X ∈ M x
  surj {x Y} : Y ∈ M x → ∃ X ≤ C.top x, P.cut x X = Y
  reg {x X} : X ≤ C.top x →
    V.Reg (D.bun x) (P.cut x X) → W.Reg (C.bun x) X

theorem Onto.framed {P : Comparison C D} {M} (h : P.Onto M) (f : D.Framed M) :
    C.Framed (fun x ↦ Set.Iic (C.top x)) := by
  have p : D.Probe C (fun x Y X ↦ X ≤ C.top x ∧ P.cut x X = Y) :=
    { top := fun x ↦ ⟨le_rfl, P.top x⟩
      bot := fun x ↦ ⟨bot_le, P.bot x⟩
      map := by
        rintro x y _ _ _ _ g ⟨a,rfl⟩ ⟨b,rfl⟩ e
        exact (P.inj (C.map_le ..) b).mp ((P.map g a).trans e)
      comap := by
        rintro x y _ _ _ _ g ⟨a,rfl⟩ ⟨b,rfl⟩ e
        exact (P.inj (C.comap_le ..) b).mp ((P.comap g a).trans e)
      reg := by rintro _ _ _ ⟨a,rfl⟩ b; exact h.reg a b
      deg := by rintro _ _ _ ⟨a,rfl⟩ b; exact P.deg (h.reg a b) }
  constructor
  · intro x X a b
    obtain ⟨y,g,m,d⟩ := f.left (h.mem a) (P.reg b)
    obtain ⟨g,c,rfl⟩ := h.surj m
    exact ⟨y,g,c,p.display (p.bot y) ⟨a,rfl⟩ ⟨c,rfl⟩ d⟩
  · intro x X a b
    obtain ⟨y,g,m,d⟩ := f.right (h.mem a) (P.reg b)
    obtain ⟨g,c,rfl⟩ := h.surj m
    exact ⟨y,g,c,p.display ⟨a,rfl⟩ (p.top y) ⟨c,rfl⟩ d⟩

end Comparison
end
end OAI.NumberTheory.BSD.RADCOM.Coh

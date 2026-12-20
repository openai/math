module

public import OAI.NumberTheory.BSD.C06.Forge.Table
import OAI.NumberTheory.BSD.C06.Orient.Shift
import OAI.NumberTheory.BSD.AG.Widths.Cross

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Scene

open EP TraceActs
open scoped Quaternion RealInnerProductSpace

structure Anchor (A : Scene) (P : A.Piece → Poly) where
  law : A.Law P
  x : A.Pair .E .M
  b : A.Pair .M .M
  nx : x.Normalized P
  nb : b.Normalized P
  px : pairing x.arr x.arr P = 1
  pb : pairing b.arr b.arr P = 1
  live : pairing b.arr.turnBoth b.arr P < 1

variable {A B : Scene} {P : A.Piece → Poly} {Q : B.Piece → Poly}
variable {i j k : Color}

@[expose] def Hom.anchor (H : A.Hom B) (s : A.Anchor P)
    (g : B.Law Q) (peq : ∀ p, Q (H.map p) = P p) :
    B.Anchor Q where
  law := g
  x := H.pair s.x
  b := H.pair s.b
  nx u v := (congrArg (fun p : Poly => p _) (peq s.x.p)).trans (s.nx u v)
  nb u v := (congrArg (fun p : Poly => p _) (peq s.b.p)).trans (s.nb u v)
  px := by rw [H.pair_arr, H.pairing_arr peq, s.px]
  pb := by rw [H.pair_arr, H.pairing_arr peq, s.pb]
  live := by
    have e : (H.arr s.b.arr).turnBoth = H.arr s.b.arr.turnBoth := rfl
    rw [H.pair_arr, e, H.pairing_arr peq]
    exact s.live

private theorem colors (i : Color) : i = .E ∨ i = .M := by cases i <;> simp


namespace Anchor
variable (s : A.Anchor P)

private abbrev tab := s.law.table s.x s.nx

private theorem exists_normal :
    ∃ r : s.tab.Rep, r.Normal s.x.arr s.b.arr s.x.phase :=
  recovery Color s.tab .E .M (by decide) colors _ _ _
    (s.law.table_live s.nx s.x s.nx s.x.arr s.b.arr s.px s.pb s.live)

private def rep := s.exists_normal.choose

private theorem normal : s.rep.Normal s.x.arr s.b.arr s.x.phase :=
  s.exists_normal.choose_spec

def val (a : A.Arr i j) : ℍ := s.rep.val a

theorem inner (a b : A.Arr i j) : ⟪s.val a,s.val b⟫ = pairing a b P :=
  s.rep.inner_val a b

theorem comp (a : A.Arr j k) (b : A.Arr i j) :
    s.val (a.comp b) = s.val a * s.val b :=
  s.rep.map_comp a b

theorem rev (a : A.Arr i j) : s.val a.rev = star (s.val a) :=
  s.rep.map_rev a

theorem x_val : s.val s.x.arr = 1 := s.normal.valX

theorem x_phase : s.val s.x.phase = qi := s.normal.valI

theorem id_val : s.val (s.x.ids i) = 1 := s.rep.map_one i

theorem detect (i j : Color) {u v : ℍ}
    (h : ∀ a : A.Arr i j, ⟪u,s.val a⟫ = ⟪v,s.val a⟫) : u = v :=
  s.normal.detect colors (i:=i) (j:=j) fun a => by rw [real_inner_comm, real_inner_comm v]; exact h a

theorem trace_val (a : A.Arr i i) : trace a P = (s.val a).re := by
  rw [← s.law.pairing_ids s.nx, ← s.inner, s.id_val,
      Quaternion.inner_def,star_one,mul_one]

theorem alpha {a b : A.Arr i j} (e : Arr.Alpha a b) :
    s.val a = s.val b := by
  apply s.detect i j
  intro c
  rw [s.inner,s.inner]
  exact s.law.pairing_alpha e (.refl _)

theorem raw (a : A.Arr j k) (b : A.Arr i j) (d : Disjoint a.scope b.scope) :
    s.val (a.raw b d) = s.val a * s.val b := by
  rw [← s.alpha (a.comp_raw b d), s.comp]

theorem turn (a : A.Arr i .M) :
    s.val a.turn = qi * s.val a := by
  rw [← s.x_phase, ← s.comp]
  apply s.detect i .M
  intro b
  rw [s.inner,s.inner]
  exact (s.law.phase_comp s.nx ..).symm

theorem selfrev {d : A.Arr i i} (e : d.rev = d) :
    s.val d = trace d P • (1:ℍ) := by
  apply s.detect i i
  intro a
  rw [s.inner, s.law.pairing_comm, s.law.pairing_selfrev a e,
      real_inner_smul_left, real_inner_comm, Quaternion.inner_def, star_one,mul_one,
      ← s.trace_val,mul_comm]

theorem atA {z : A.Pair i j} (nz : z.Normalized P) :
    s.val z.atA = 1 := by rw [s.selfrev z.rev_atA, nz.traceA, one_smul]

theorem atB {z : A.Pair i j} (nz : z.Normalized P) :
    s.val z.atB = 1 := by rw [s.selfrev z.rev_atB, nz.traceB, one_smul]

theorem norm_one (a : A.Arr i j) :
    ‖s.val a‖ = 1 ↔ pairing a a P = 1 := by
  rw [← s.inner, real_inner_self_eq_norm_sq]
  constructor
  · intro h; rw [h,one_pow]
  · intro h; nlinarith [norm_nonneg (s.val a)]

theorem b_unit : ‖s.val s.b.arr‖ = 1 :=
  (s.norm_one _).mpr s.pb

theorem span (q : ℍ) :
    ∃ z w : ℂ, (z:ℍ) + w * s.val s.b.arr = q := by
  have h : 0 < (s.val s.b.arr).imJ := s.normal.pos
  have k : (s.val s.b.arr).imK = 0 := s.normal.zero
  generalize s.val s.b.arr = β at *
  let w : ℂ := ⟨q.imJ / β.imJ, q.imK / β.imJ⟩
  let r := q - w * β
  refine ⟨⟨r.re,r.imI⟩,w,?_⟩
  rw [← eq_sub_iff_add_eq]
  ext
  · rfl
  · rfl
  · simp [w,k,h.ne']
  · simp [w,k,h.ne']

end Anchor

namespace Hom

variable (H : A.Hom B) (s : A.Anchor P)
variable (g : B.Law Q) (peq : ∀ p, Q (H.map p) = P p)

set_option backward.isDefEq.respectTransparency false in
private def pull : s.tab.Rep where
  val a := (H.anchor s g peq).val (H.arr a)
  map_comp a b := by
    change (H.anchor s g peq).val (H.arr (Arr.comp a b)) = _
    rw [H.arr_comp, (H.anchor s g peq).comp]
  map_rev a := by
    change (H.anchor s g peq).val (H.arr (Arr.rev a)) = _
    rw [H.arr_rev, (H.anchor s g peq).rev]
  map_one i := by
    change (H.anchor s g peq).val (H.arr (s.x.ids i)) = _
    rw [← H.pair_ids]
    exact (H.anchor s g peq).id_val
  inner_val a b := by rw [(H.anchor s g peq).inner,H.pairing_arr peq]; rfl

theorem val_arr (a : A.Arr i j) :
    (H.anchor s g peq).val (H.arr a) = s.val a := by
  have n := (H.anchor s g peq).normal
  have hx : (H.anchor s g peq).x = H.pair s.x := rfl
  have hb : (H.anchor s g peq).b = H.pair s.b := rfl
  rw [hx, hb, H.pair_arr, H.pair_arr, H.pair_phase] at n
  have p : (H.pull s g peq).Normal s.x.arr s.b.arr s.x.phase :=
    ⟨n.valX,n.valI,n.pos,n.zero⟩
  exact p.unique s.normal colors a

end Hom

namespace Anchor

theorem detect_disjoint (s : A.Anchor P) (i j : Color) (avoid : Scope) {u v : ℍ}
    (h : ∀ a : A.Arr i j, Disjoint a.scope avoid →
      ⟪u,s.val a⟫ = ⟪v,s.val a⟫) : u = v := by
  apply s.detect i j
  intro a
  rw [s.alpha (a.alpha_fresh avoid)]
  exact h _ (a.disjoint avoid)

end Anchor

namespace Hom

variable (H : A.Hom B) (s : A.Anchor P)
variable (g : B.Law Q) (peq : ∀ p, Q (H.map p) = P p)

theorem by_fresh (a : B.Arr i j) (old : A.Arr i j)
    (extra : Scope)
    (h : ∀ t : A.Arr i j, Disjoint a.scope t.scope → Disjoint old.scope t.scope →
      Disjoint extra t.scope →
      rawPair Q a (H.arr t) = rawPair P old t) :
    (H.anchor s g peq).val a = s.val old := by
  apply s.detect_disjoint i j (a.scope ∪ old.scope ∪ extra)
  intro t d
  obtain ⟨d',d3⟩ := Finset.disjoint_union_left.mp d.symm
  obtain ⟨d1,d2⟩ := Finset.disjoint_union_left.mp d'
  rw [s.inner,s.law.pairing_raw _ _ d2,
      ← H.val_arr s g peq t, (H.anchor s g peq).inner,
      g.pairing_raw _ _ (by simpa)]
  exact h t d1 d2 d3

end Hom

namespace Anchor

variable (s : A.Anchor P)

/-- The value of an arrow with no internal knots. -/
@[expose] def simple (p : A.Piece) {x y : MarkRow}
    (hx : RealRowIn (A.scope p) i x) (hy : RealRowIn (A.scope p) j y) : ℍ :=
  s.val (.bare p x y hx hy)

variable (p : A.Piece) {x y z : MarkRow} (hx : RealRowIn (A.scope p) i x)

theorem simple_rev (hy : RealRowIn (A.scope p) j y) :
    s.simple p hy hx = star (s.simple p hx hy) :=
  s.rev (.bare p x y hx hy)

private theorem barePair (hy : RealRowIn (A.scope p) j y)
    (a : A.Arr i j) :
    rawPair P (.bare p x y hx hy) a =
      opTrace (e x a.x * e y a.y * a.op) (P (A.join p a.p)) := by
  simp [rawPair, Arr.bare, Arr.op]

theorem simple_add (hy : RealRowIn (A.scope p) j y) (hz : RealRowIn (A.scope p) j z) :
    s.simple p hx (RealRowIn.add hy hz) = s.simple p hx hy + s.simple p hx hz := by
  apply s.detect i j
  intro a
  rw [inner_add_left]
  simp only [simple, s.inner, pairing_def, barePair]
  have sc {w} (hw : RealRowIn (A.scope p) j w) : (Arr.bare p x w hx hw).scope = A.scope p := rfl
  simp only [sc,e,crossW_add_left,map_add,neg_add,mul_add,add_mul,
    opTrace_apply,add_smul,Poly.add_apply]

theorem simple_real
    (hy : RealRowIn (A.scope p) j y)
    (r : ℝ) (hr : RealRowIn (A.scope p) j (r • y)) :
    s.simple p hx hr = r • s.simple p hx hy := by
  apply s.detect i j
  intro a
  rw [real_inner_smul_left]
  simp only [simple, s.inner, pairing_def, barePair]
  have sc {w} (hw : RealRowIn (A.scope p) j w) : (Arr.bare p x w hx hw).scope = A.scope p := rfl
  simp only [sc,e,crossW_smul_left,map_smul, ← smul_neg,mul_smul_comm,smul_mul_assoc,
    opTrace_apply,smul_assoc,Poly.smul_apply]
  exact mul_left_comm ..

theorem simple_complex
    (hy : RealRowIn (A.scope p) .M y) (c : ℂ) :
    s.simple p hx (cm hy c) = (c:ℍ) * s.simple p hx hy := by
  have hr {w} (hw : RealRowIn (A.scope p) .M w) (r : ℝ) :
      RealRowIn (A.scope p) .M (r • w) := by
    simpa using cm hw r
  have e : c • y = c.re • y + c.im • (Complex.I • y) := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
    simp
  have congr {w w'} (he : w = w') (h : RealRowIn (A.scope p) .M w)
      (h' : RealRowIn (A.scope p) .M w') :
      s.simple p hx h = s.simple p hx h' := by cases he; rfl
  have turnY : s.simple p hx (cm hy Complex.I) = qi * s.simple p hx hy :=
    s.turn (.bare p x y hx hy)
  have cval : (c:ℍ) = c.re • (1:ℍ) + c.im • qi := by ext <;> simp [qi]
  rw [congr e _ (RealRowIn.add (hr hy _) (hr (cm hy _) _)),
      s.simple_add p hx (hr hy _) (hr (cm hy Complex.I) _),
      s.simple_real _ _ hy, s.simple_real _ _ (cm hy _), turnY, cval,
      add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]

theorem mix (q : ℍ) (hq : ‖q‖ = 1) :
    ∃ c d : ℂ, ∃ hw : RealRowIn s.b.scope .M (c • s.b.a.row + d • s.b.b.row),
      s.simple s.b.p s.b.ain hw = q ∧ s.simple s.b.p hw hw = 1 := by
  let β := s.val s.b.arr
  have aa : s.simple _ s.b.ain s.b.ain = 1 := s.atA s.nb
  have bb : s.simple _ s.b.bin s.b.bin = 1 := s.atB s.nb
  have ab : s.simple _ s.b.ain s.b.bin = β := rfl
  have ba : s.simple _ s.b.bin s.b.ain = star β := s.simple_rev _ s.b.ain s.b.bin
  obtain ⟨c,d,hcd⟩ := s.span q
  change (c:ℍ) + d * β = q at hcd
  have wc := cm s.b.ain c
  have wd := cm s.b.bin d
  have hw := RealRowIn.add wc wd
  have m {v} (hv : RealRowIn s.b.scope .M v) :
      s.simple _ hv hw = c * s.simple _ hv s.b.ain + d * s.simple _ hv s.b.bin := by
    rw [s.simple_add _ _ wc wd,
        s.simple_complex _ _ s.b.ain, s.simple_complex _ _ s.b.bin]
  have u (r : ℍ) (hr : ‖r‖ = 1) : r * star r = 1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hr]
    simp
  have aw : s.simple _ s.b.ain hw = q := by rw [m,aa,ab,mul_one,hcd]
  have bw : s.simple _ s.b.bin hw = q * star β := by
    rw [m,ba,bb,← hcd,add_mul,mul_assoc, u β s.b_unit]
  refine ⟨c,d,hw,aw,?_⟩
  rw [m, s.simple_rev _ s.b.ain hw, s.simple_rev _ s.b.bin hw,
      aw,bw,star_mul,star_star,
      ← mul_assoc, ← add_mul, hcd, u q hq]

end Anchor

end OAI.NumberTheory.BSD.C06.Scene

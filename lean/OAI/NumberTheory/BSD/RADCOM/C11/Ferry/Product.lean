module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Spectator
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Chest
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Merge
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Box

/-!
# Product comparison for paired displays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open C12 CategoryTheory
open scoped Quaternion

/-! ## Vertical product -/

namespace Chest

variable {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length] [C.Ranked]
variable {a : ℕ} {I : Type} [Fintype I] {S T : Shell C} (b : Chest S T a I)

abbrev split (L M : AG.Line b.X) : AG.Line b.P :=
  L.pull b.left + M.pull b.right

def glue (L M : AG.Line b.X) : C.Arr :=
  b.j.mergeLine (b.one.op.lframe L) (b.one.op.lframe M) (b.two.op.lframe (b.split L M))

theorem actor_glue (L M) :
    ∃ a, b.glue L M = (b.two.op.act a).arr := by
  rw [glue, Op.Joins.mergeLine, Arr.comp_id (b.two.op.val ..).on.src]
  exact ⟨_, rfl⟩

theorem glue_on (L M) : b.glue L M :ₒ b.W * b.W ⟶ b.W * b.W := by
  obtain ⟨a, e⟩ := b.actor_glue L M
  rw [e]
  exact (b.two.op.act a).on

theorem natural {L L' M M' : AG.Line b.X} {s t : b.X.Fn}
    (hs : s ∈ (L'-L).sects) (ht : t ∈ (M'-M).sects) :
    b.two.sect (b.split L M) (b.split L' M')
        (b.left.comap s * b.right.comap t) ⊚ b.glue L M =
      b.glue L' M' ⊚ ((b.one.sect L L' s) * (b.one.sect M M' t)) :=
  b.j.natural_mergeLine (b.one.op.lframe_spec L) (b.one.op.lframe_spec M)
    (b.two.op.lframe_spec _) (b.one.op.lframe_spec L') (b.one.op.lframe_spec M')
    (b.two.op.lframe_spec _) hs ht

namespace Valid
variable [C.Ab] [C.Rectangle] [C.Biexact] {b}

variable {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {β : S.Box S T}
variable (h : b.Valid c d β)
include h

theorem isom_glue (z w) (L M) :
    (d z w).Isom (β.box (b.one.ev L) (b.one.ev M))
      (b.two.ev (b.split L M)) (b.glue L M) :=
  b.j.isom_line (h.boxed z w) (h.one z).good (h.one w).good
    (h.two z w).robust (h.box z w)
    (b.one.op.lframe_spec L) (b.one.op.lframe_spec M)
    (b.two.op.lframe_spec _)

omit [C.Biexact] in
theorem integral_box_base {z w f} (hf : b.two.Acts (d z w) f) :
    (d z w).Integral (β.box b.one.base b.one.base) (β.box b.one.base b.one.base) f :=
  let law := (h.two z w).law
  let e := (h.box z w).symm law
  (hf.integral.change_src law e).change_tgt law e

theorem integral_box_left {z w f} (hf : b.two.Acts (d z w) f) (L) :
    (d z w).Integral (β.box (b.one.ev L) b.one.base) (β.box (b.one.ev L) b.one.base) f := by
  have r := h.two z w
  have e := (b.j.isom_left (h.boxed z w) (h.one z).good (h.one w).law r.good
    (h.one w).ok (h.one w).eta (h.box z w) (b.one.op.lframe_spec L)).symm r.law
  have i := r.good.integral_line_of_centralizes (p := ⟨f, hf.on r⟩)
    (fun a => Ob.Hom.ext (hf.comm a).symm) hf.integral
    (b.j.left.lframe (b.one.op.lframe_spec L))
  exact (i.change_src r.law e).change_tgt r.law e

end Valid
end Chest

/-! ## Realization of a chest -/

variable {D : Coh} [D.Strict] [D.Linear KB]

/-- Chest with displays. -/
structure Paint (S T : Shell D.G) (a : ℕ) (I : Type) [Fintype I] (J : Type*) where
  k : Chest S T a I
  Q : D.G.Ob
  unary : J → S.F → D.C.Ob
  pair : J → J → T.F → D.C.Ob

namespace Paint

variable {S T : Shell D.G} {a : ℕ} {I : Type} [Fintype I] {J : Type*}
variable (p : Paint S T a I J)

structure Valid (c : ℍ → Chart S ℝ) (d : ℍ → ℍ → Chart T ℝ) (B : S.Box S T) (v : J → ℍ) : Prop where
  chest : p.k.Valid c d B
  unary (m) : Display p.Q (c (v m)) (p.unary m)
  pair (m n) : Display (p.Q*p.Q) (d (v m) (v n)) (p.pair m n)
  pairs (m n) : Pairs p.Q p.Q B (p.unary m) (p.unary n) (p.pair m n)

abbrev B := p.Q * p.k.W

def g : Gauge p.Q.tensorLeft p.k.W p.B := Gauge.left _ _

def g2 : Gauge (p.Q*p.Q).tensorLeft (p.k.W*p.k.W) (p.B*p.B) := Gauge.pair _ _

omit [D.Strict] in
theorem dag_mul {f g : D.G.Arr}
    (hf : f :ₒ p.k.W ⟶ p.k.W) (hg : g :ₒ p.k.W ⟶ p.k.W) :
    p.g2.dag (f*g) = p.g.dag f * p.g.dag g := by
  rw [g2, Paint.g, Gauge.dag_pair_mul _ hf hg, Gauge.dag_left _ hf, Gauge.dag_left _ hg]

def base (m) := p.unary m p.k.one.base
def e (m) (L) := p.unary m (p.k.one.ev L)
def e2 (m n) (L) := D.transport (p.pair m n (p.k.two.ev L)) p.g2.σ

def one (m) := line p.k.one p.g (p.e m)
def two (m n) := line p.k.two p.g2 (p.e2 m n)

/-- Product comparison. -/
def gamma (m n) (L M : AG.Line p.k.X) :=
  D.lift (p.e m L * p.e n M) (p.e2 m n (p.k.split L M)) (p.g2.dag (p.k.glue L M))

namespace Valid

variable {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {b : S.Box S T}
variable {v : J → ℍ} {p} (h : p.Valid c d b v)
include h

theorem one (m) : Realizes p.k.one (c (v m)) (p.unary m) p.g (p.e m) :=
  let r := h.chest.one (v m)
  ⟨r, h.unary m, fun L => (h.unary m).left (r.ev_ok L) (r.ev_eta L)⟩

theorem two (m n) : Realizes p.k.two (d (v m) (v n)) (p.pair m n) p.g2 (p.e2 m n) :=
  let r := h.chest.two (v m) (v n)
  ⟨r, h.pair m n, fun L =>
    (h.pair m n).direct.realize p.g2.link (r.ev_ok L) (r.ev_eta L)⟩

theorem base (m) :
    Realized (p.unary m) p.k.one.base (p.base m) p.g.link :=
  (h.unary m).left (h.chest.one (v m)).ok (h.chest.one (v m)).eta

theorem form (m) : D.Form (p.base m) p.B := (h.base m).form

theorem base2 (m n) :
    Realized (p.pair m n) p.k.two.base (p.base m * p.base n) p.g2.link := by
  have d2 := h.pair m n
  have r := h.chest.two (v m) (v n)
  refine ⟨r.ok, r.eta, ?_⟩
  have a := h.chest.one (v m)
  have e := (h.pairs m n).pair a.ok a.eta a.ok a.eta
  have i := e.isom.comp (d2.isom ((h.chest.box _ _).symm r.law))
  rw [← Ob.id_mul, Arr.comp_id] at i
  · exact i
  · exact p.g2.on.src

theorem isom_gamma (m n L M) :
    D.Isom (p.e m L * p.e n M) (p.e2 m n (p.k.split L M)) (p.g2.dag (p.k.glue L M)) :=
  let r := h.chest.one (v m)
  let x : Realized (p.pair m n) (b.box (p.k.one.ev L) (p.k.one.ev M))
      (p.e m L * p.e n M) p.g2.link :=
    (h.pairs m n).pair (r.ev_ok L) (r.ev_eta L) (r.ev_ok M) (r.ev_eta M)
  x.map_isom ((h.two m n).at_ev _) (h.pair m n) (h.chest.isom_glue _ _ L M)

theorem eta_gamma (m n L M) :
    D.η.arr (p.gamma m n L M) = p.g2.dag (p.k.glue L M) :=
  (h.isom_gamma m n L M).eta_lift

theorem product (m n) :
    (p.two m n).Product p.k.left p.k.right (p.one m) (p.one n) (p.gamma m n) where
  on L M := D.lift_on _ _ _
  iso L M := (h.isom_gamma m n L M).iso_lift
  natural L L' M M' s t hs ht := by
    have hst : p.k.left.comap s * p.k.right.comap t ∈
        (p.k.split L' M' - p.k.split L M).sects := by
      unfold Chest.split
      rw [add_sub_add_comm, ← AG.Line.pull_sub, ← AG.Line.pull_sub]
      exact AG.Line.mul_mem (AG.Line.comap_mem _ _ hs) (AG.Line.comap_mem _ _ ht)
    have i := (h.one m).sect hs
    have j := (h.one n).sect ht
    have R := (h.isom_gamma m n L' M').lift_comp (i.mul j)
    rw [i.lift_mul j] at R
    refine (((h.two m n).sect hst).lift_comp (h.isom_gamma m n L M).toIntegral).symm.trans
      (Eq.trans ?_ R)
    have f := p.k.one.sect_on L L' s
    have g := p.k.one.sect_on M M' t
    rw [← p.dag_mul f g,
      ← p.g2.dag_comp (p.k.two.sect_on ..) (p.k.glue_on ..),
      ← p.g2.dag_comp (p.k.glue_on ..) (f.mul g), p.k.natural hs ht]

/-! ## Spectators -/

end Valid

def rho (a) := p.g.dag (p.k.one.op.act a).arr

def rho2 (a) := p.g2.dag (p.k.two.op.act a).arr

omit [D.Strict] in
theorem rho_left (a) : p.rho2 (p.k.j.left.φ a) = p.rho a * p.B.id := by
  have e := p.k.j.natural_left a
  have f := (p.k.one.op.act a).on
  rw [Arr.id_comp (f.mul (idOn _)).tgt, Arr.comp_id (p.k.two.op.act _).on.src] at e
  rw [rho2, rho, ← e, p.dag_mul f (idOn _), Gauge.dag_id]

omit [D.Strict] in
theorem rho_right (a) : p.rho2 (p.k.j.right.φ a) = p.B.id * p.rho a := by
  have e := p.k.j.natural_right a
  have f := (p.k.one.op.act a).on
  rw [Arr.id_comp ((idOn _).mul f).tgt, Arr.comp_id (p.k.two.op.act _).on.src] at e
  rw [rho2, rho, ← e, p.dag_mul (idOn _) f, Gauge.dag_id]

namespace Valid

variable {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {b : S.Box S T}
variable {v : J → ℍ} {p} (h : p.Valid c d b v)
include h

variable {f : D.G.Arr}

theorem rho_comm {z w} (hf : p.k.two.Acts (d z w) f) (a) :
    p.rho2 a ⊚ p.g2.dag f = p.g2.dag f ⊚ p.rho2 a :=
  p.g2.comm (p.k.two.op.act a).on (hf.on (h.chest.two z w)) (hf.comm a)

theorem rho_left_comm {z w} (hf : p.k.two.Acts (d z w) f) (a) :
    p.rho a * p.B.id ⊚ p.g2.dag f = p.g2.dag f ⊚ p.rho a * p.B.id := by
  rw [← rho_left]
  exact h.rho_comm hf _

theorem amp_comm_of (o : f :ₒ p.B*p.B*p.B ⟶ p.B*p.B*p.B)
    (k : ∀ a ∈ Set.range p.k.j.left.φ ∪ Set.range p.k.j.right.φ,
      p.rho2 a * p.B.id ⊚ f = f ⊚ p.rho2 a * p.B.id) (a) :
    p.rho2 a * p.B.id ⊚ f = f ⊚ p.rho2 a * p.B.id := by
  let φ := (p.g2.amp p.B).send.comp (p.k.two.op.act.toRingHom)
  let y : (p.B*p.B*p.B).End := ⟨f, o⟩
  have eq (a) : (φ a).arr = p.rho2 a * p.B.id :=
    p.g2.dag_amp p.B (p.k.two.op.act a).on
  rw [← eq]
  have c : Commute (φ a) y := by
    refine h.chest.gen.comm_map φ ?_ a
    intro b hb
    apply Ob.Hom.ext
    rw [Ob.Hom.arr_mul, Ob.Hom.arr_mul, eq]
    exact k b hb
  exact congrArg Ob.Hom.arr c.eq

theorem amp_comm {z w} (hf : p.k.two.Acts (d z w) f) (a) :
    p.rho2 a * p.B.id ⊚ p.B.id * p.g2.dag f =
      p.B.id * p.g2.dag f ⊚ p.rho2 a * p.B.id := by
  have F := p.g2.dag_on f
  have i := idOn p.B
  have i2 := idOn (p.B * p.B)
  apply h.amp_comm_of
  · rw [mul_assoc p.B p.B p.B]
    exact i.mul F
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [rho_left, mul_assoc, ← Ob.id_mul]
    have A : p.rho a :ₒ p.B ⟶ p.B := p.g.dag_on _
    rw [← Arr.comp_mul_comp (i.tgt.trans A.src.symm) (F.tgt.trans i2.src.symm),
      ← Arr.comp_mul_comp (A.tgt.trans i.src.symm) (i2.tgt.trans F.src.symm),
      Arr.comp_id A.src, Arr.id_comp F.tgt, Arr.id_comp A.tgt, Arr.comp_id F.src]
  · rw [rho_right, mul_assoc]
    have A : p.rho a :ₒ p.B ⟶ p.B := p.g.dag_on _
    rw [← Arr.id_mul_comp _ (F.tgt.trans (A.mul i).src.symm),
      ← Arr.id_mul_comp _ ((A.mul i).tgt.trans F.src.symm),
      h.rho_left_comm hf]

theorem integral (m n) (hf : p.k.two.Acts (d (v m) (v n)) f) :
    D.Integral (p.base m * p.base n) (p.base m * p.base n) (p.g2.dag f) :=
  (h.base2 m n).integral (h.base2 m n) (h.pair m n).direct hf.integral

theorem compat (m n) (hf : p.k.two.Acts (d (v m) (v n)) f) :
    (p.two m n).Compat (p.gamma m n) (p.g2.dag f) where
  acts := (h.two m n).acts hf
  comm L M := by
    obtain ⟨a, e⟩ := p.k.actor_glue L M
    rw [h.eta_gamma, e]
    exact h.rho_comm hf a

variable [Coh.ChartTheory]

theorem acts_amp (m n) (hf : p.k.two.Acts (d (v m) (v n)) f) :
    ((p.one m).amp (p.base n)).Acts (p.g2.dag f) :=
  (h.one m).spectator (h.base m) (h.form n)
    (h.integral m n hf) (h.rho_left_comm hf)

theorem compat_amp (m n t) (hf : p.k.two.Acts (d (v n) (v t)) f) :
    ((p.two m n).amp (p.base t)).Compat (fun L M => p.gamma m n L M * (p.base t).id)
      (p.B.id * p.g2.dag f) where
  acts := by
    refine (h.two m n).spectator (h.base2 m n) (h.form t) ?_ (h.amp_comm hf)
    have i := D.integral_id (h.form m).bundle
    rw [(h.form m).eta] at i
    rw [mul_assoc (p.base m)]
    exact i.mul (h.integral n t hf)
  comm L M := by
    obtain ⟨a, e⟩ := p.k.actor_glue L M
    rw [Map.arr_mulT, Map.arr_idT, h.eta_gamma, (h.form t).eta, e]
    exact h.amp_comm hf a

end Valid
end Paint
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry

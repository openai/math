module
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Image
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transport

/-!
# Coupons

On a grid in the split widths of an exterior product of Fine pens,
a flat cut gives an Exhibits datum: the quotient by this cut on
the grid is another Fine pen (restricted). Conversely, any such
exhibition witnesses flatness and computes the Gram.

Also here: loose coupons, without partition stability.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

variable {T : Tower} {G N : Sheet}

abbrev Price := HMat ℕ → ℕ → ℍ → Prop

namespace Coupon

section Defs

variable (c : Coupon T G)

structure Stage [G.Linear KB] (F : Pen T G) : Prop where
  left : c.Z.Fine
  right : F.Fine
  disjoint : Disjoint c.Z.supp F.supp
  grid : Grid (c.Z.supp ∪ F.supp) c.D
  nonempty : c.D.Nonempty
  subset : c.D ⊆ boxDom c.Z.dom F.dom

variable [G.Tensor]

@[expose]
def image [G.Ab] (F : Pen T G) : Pen T G :=
  ((c.pair F).quot c.cut).up

structure Exhibits [G.Linear KB] (F Q : Pen T G) : Prop where
  fine : Q.Fine
  supp : Q.supp = c.Z.supp ∪ F.supp
  subset : c.D ⊆ Q.dom
  presents : ∃ a, (c.pair F).Presents c.cut Q a

structure Accepts [G.Ab] [G.Length] (Y : Tests T G) (x : ℕ) (F : Pen T G) (p : Price) :
    Prop where
  flat : c.Flat F
  price : ∀ d ∈ c.D, ∀ z ∈ c.Z.supp, p d z (c.gram Y F d x z)

end Defs

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Pen.Presents.of_eqOn {F F' Q Q' : Pen T G} {X a}
    (h : F.Presents X Q a) (hd : F'.dom ⊆ F.dom)
    (hf : F'.EqOn F F'.dom) (hq : Q'.EqOn Q F'.dom) :
    F'.Presents X Q' a :=
  ⟨(h.toHomOn.mono hd).of_eqOn hf hq, fun hu => h.epi (hd hu), fun hu => h.ker (hd hu)⟩

variable [G.Tensor] {c : Coupon T G} {F Q : Pen T G}

lemma pair_supp : (c.pair F).supp = c.Z.supp ∪ F.supp := rfl
lemma pair_dom : (c.pair F).dom = c.D := rfl

lemma image_supp [G.Ab] : (c.image F).supp = c.Z.supp ∪ F.supp := rfl
lemma image_dom [G.Ab] : (c.image F).dom = hull (c.Z.supp ∪ F.supp) c.D := rfl

lemma Flat.flatCut (h : c.Flat F) : (c.pair F).FlatCut c.cut := h

variable [G.Linear KB]

section
variable [T.Laws] [Laws] [G.Ab] [G.Biexact] [G.Compatible KB]

namespace Stage
variable (h : c.Stage F)
include h

lemma prod : (c.Z.prod F).Fine := h.left.prod h.right h.disjoint

lemma product : (c.Z.prod F).Product c.Z F := h.left.product h.right h.disjoint

lemma subset_prod : c.D ⊆ (c.Z.prod F).dom := h.subset.trans h.product.subset

lemma rawEx : (c.pair F).RawEx := h.prod.ex.rawEx.over h.subset_prod h.grid

lemma linear : (c.pair F).Linear := h.prod.linear.over h.subset_prod

lemma obj {u v} (hu : u ∈ c.Z.dom) (hv : v ∈ F.dom) :
    (c.pair F).obj (u+v) = c.Z.obj u * F.obj v := h.product.obj hu hv

lemma exhibits_image (hc : c.Flat F) : c.Exhibits F (c.image F) := by
  have hs := hc.flatCut.toStable
  have hr := h.rawEx.quot hc
  have hd := hr.toWidths.subset_up
  exact ⟨⟨hr.up_ex, hr.rawLex.up_linear (h.linear.quot hs), h.nonempty.mono hd⟩,
    rfl, hd, _, hs.presents.of_eqOn subset_rfl (.refl ..) hr.rawLex.up_eqOn⟩

end Stage

namespace Exhibits
variable (e : c.Exhibits F Q) (h : c.Stage F)
include e h

lemma flat : c.Flat F :=
  e.presents.choose_spec.flatCut h.rawEx e.fine.lex.rawLex e.subset

omit [G.Ab] [G.Biexact] [G.Compatible KB] in
lemma iso {R : Pen T G} (g : c.Exhibits F R) : ∃ a, Q.Iso R a := by
  obtain ⟨a, ha, -⟩ := e.presents.choose_spec.compare g.presents.choose_spec
  exact ⟨_, (ha.extend e.fine.lex g.fine.lex (Set.subset_inter e.subset g.subset)
    (g.supp.symm ▸ (h.grid.board h.nonempty).cofinal)).1⟩

variable [G.Length] {Y : Tests T G}

lemma gram (hy : Y.Valid) (d) :
    c.gram Y F d = Q.gram Y Ob.rk d := by
  have g := h.exhibits_image (e.flat h)
  obtain ⟨_, ha⟩ := g.iso h e
  exact hy.iso_gram_rank g.fine e.fine e.supp.symm ha d

lemma accepts {x : ℕ} {p : Price} (hy : Y.Valid)
    (hp : ∀ d ∈ c.D, ∀ z ∈ c.Z.supp, p d z (Q.gram Y Ob.rk d x z)) :
    c.Accepts Y x F p :=
  ⟨e.flat h, fun d hd z hz => (e.gram h hy d).symm ▸ hp d hd z hz⟩

end Exhibits

end

variable {r : Recipe}

structure Loose (c : Coupon T G) (η : N.Map G) (v : Voter T N r) : Prop where
  stage : c.Stage (v.pen.push η)
  card : c.Z.supp.card ≤ 1
  axes {z} : z ∈ c.Z.supp → color z = .E ∧ z ≠ r.x ∧ z ≠ r.a ∧ z ≠ r.b
  flat : c.Flat (v.pen.push η)

lemma Valid.loose [N.Linear KB] {η : N.Map G} [η.Linear KB] [η.Total] [η.ExactOn]
    {v : Voter T N r} (hc : c.Valid η v) (hv : v.Valid) :
    c.Loose η v :=
  ⟨⟨hc.fine, hv.toFine.pushT η, Finset.disjoint_left.mpr fun _ hz hz' =>
     (hc.axes hz).2.1 (Finset.mem_singleton.mp (hv.supp ▸ hz')),
     hc.grid, hc.nonempty, hc.subset⟩,
   hc.card, hc.axes, hc.flat⟩

omit [G.Tensor] in
lemma Stage.change {F' : Pen T G} (h : c.Stage F) (hf : F'.Fine)
    (hs : F'.supp = F.supp) (hd : F'.dom = F.dom) :
    c.Stage F' :=
  ⟨h.left, hf, hs.symm ▸ h.disjoint, hs.symm ▸ h.grid, h.nonempty, hd.symm ▸ h.subset⟩

lemma Stage.spect [G.Rectangle] (h : c.Stage F) (U : G.Ob) :
    (c.spect U).Stage F :=
  ⟨h.left, h.right, h.disjoint, h.grid, h.nonempty, h.subset⟩

lemma Stage.piece (h : c.Stage F) (η : N.Map G) (v : Voter T N r) (j i) :
    (c.piece η v j i).Stage F :=
  ⟨h.left, h.right, h.disjoint, h.grid, h.nonempty, h.subset⟩

variable [G.Rectangle] [G.Ab] [G.Biexact] [G.Compatible KB] [T.Laws] [Laws]
variable {F' : Pen T G} {U : G.Ob}

omit [G.Rectangle] in
lemma Stage.spect_obj (h : c.Stage F) (h' : c.Stage F')
    (hd : F'.dom = F.dom) (ho : ∀ d, F'.obj d = F.obj d * U)
    {d} (hd₀ : d ∈ c.D) :
    (c.pair F').obj d = (c.pair F).obj d * U := by
  obtain ⟨_, ha, _, hb, rfl⟩ := h.subset hd₀
  rw [h'.obj ha (hd.symm ▸ hb), h.obj ha hb, ho, mul_assoc]

lemma Stage.spect_le (h : c.Stage F) (hc : c.Flat F) (h' : c.Stage F')
    (hd : F'.dom = F.dom) (ho : ∀ d, F'.obj d = F.obj d * U)
    {d} (hd₀ : d ∈ c.D) :
    (c.spect U).cut d ≤ ((c.pair F').obj d).full := by
  rw [h.spect_obj h' hd ho hd₀]
  exact Cut.mul_le_full (hc.flatCut.le hd₀) le_rfl

end Coupon

variable {r : Recipe} [N.Tensor] [G.Tensor] (η : N.Map G) {U : N.Ob}

namespace Reset

abbrev g (R : Reset T r U) (v : Voter T N r) : Pen T G := (R.apply v).push η

@[expose]
def Natural (R : Reset T r U) (v w : Voter T N r) (f : HMat ℕ → G.Arr) : Prop :=
  (R.g η v).Hom (R.g η w) (fun d => f d * (η.ob U).id)

@[expose]
def Owns [G.Rectangle] [G.Ab] [G.Length] (Y : Tests T G)
    (R : Reset T r U) (v : Voter T N r) (c : Coupon T G) (p : Price) : Prop :=
  (c.spect (η.ob U)).Accepts Y r.x (R.g η v) p

omit [G.Tensor] in
lemma g_supp (R : Reset T r U) (v) : (R.g η v).supp = (v.pen.push η).supp := R.supp v

omit [G.Tensor] in
lemma g_dom (R : Reset T r U) (v) : (R.g η v).dom = (v.pen.push η).dom := R.dom v

lemma g_obj [η.Total] [η.Sym] [η.StrictMul] (R : Reset T r U) (v d) :
    (R.g η v).obj d = (v.pen.push η).obj d * η.ob U := by
  rw [g, push_obj, R.obj, η.ob_mulT]
  rfl

end Reset

namespace Coupon

variable [G.Ab] [G.Length] (Y : Tests T G)

@[expose]
def rotatedPrice (v : Voter T N r) (c : Coupon T G) (q : ℍ) : Price :=
  fun d z s => s = q * c.gram Y (v.pen.push η) d r.x z

@[expose]
def patchPrice (v : Voter T N r) (c : Coupon T G) (j : ℕ) : Price :=
  fun d z s => s = c.patch η Y v d z j

@[expose]
def finalPrice (v : Voter T N r) (c : Coupon T G) : Price :=
  fun d z s => ∀ t, Tendsto (c.patch η Y v d z) atTop (𝓝 t) → s = t

end Coupon

end OAI.NumberTheory.BSD.RADCOM.Rot

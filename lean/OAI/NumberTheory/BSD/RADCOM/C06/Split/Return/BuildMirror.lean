module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Mirror
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.View
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Ready
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Inducing the shared-factor map

The old cut embedding into the retained carpet makes a comparison into any
exact anchor view of that carpet. Thus extend to a map of coherent categories.
The extension may not send old anchors *literally* to the anchors of the view,
only up to specified isomorphisms. Pull cuts through those isomorphisms and
through the exact view. This yields the mirror.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log Mirror

variable {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] {B : W.C.Ob} {R : Retention B}
variable {A : W.Anchors I} {A' : V.Anchors I} {h : R.Good}
variable {P : Carpet (studio I)} {x y : Expr I}

namespace Tail.View
variable (v : View (h.system A) P)

/-- Old cuts as carpet cuts. -/
def ink (x : Expr I) (u : W.G.Cut) : P.Cut x :=
  Classical.epsilon fun q => v.cut q = u * (gen B).full

theorem uniq {p q : P.Cut x} (e : v.cut p = v.cut q) : p = q := v.inj e

variable [W.Dense]

theorem cut_ink {u} (hu : u ≤ A.top x) : v.cut (v.ink x u) = u * (gen B).full := by
  have c := (Coh.Dense.visible (show W.Host (A.bun x) u from ⟨A.bundle x, hu⟩)).mem_closure
  exact Classical.epsilon_spec (v.surj (x := x)
    (map_mem_closure (continuous_id.mul continuous_const) c (fun _ => h.old)))

def paint : P.Paint A where
  cut := v.ink
  top x := v.uniq (by rw [v.cut_ink le_rfl, v.top, target, Ob.full_mul])
  bot x := v.uniq (by rw [v.cut_ink bot_le, v.bot, Cut.bot_mul_cut])
  inf hu hw := v.uniq (by rw [v.cut_ink (inf_le_left.trans hu), v.inf, v.cut_ink hu,
    v.cut_ink hw, Cut.inf_mul_cut hu hw le_rfl])
  sup hu hw := v.uniq (by rw [v.cut_ink (sup_le hu hw), v.sup, v.cut_ink hu,
    v.cut_ink hw, Cut.sup_mul_cut])
  map f _ hu := v.uniq (by
    rw [v.cut_ink (A.map_le ..), v.map, v.cut_ink hu, arrow,
      Arr.map_mul_id (by rw [A.src_arr]; exact hu) le_rfl])
  comap f _ hu := v.uniq (by
    rw [v.cut_ink (A.comap_le ..), v.comap, v.cut_ink hu, arrow,
      Arr.comap_mul_id (by rw [A.tgt_arr]; exact hu)])
  right y hu := v.uniq (by
    rw [v.cut_ink (A.mul_le hu le_rfl), v.right, v.cut_ink hu, Tail.right,
      cyl_prod hu le_rfl])
  len_cut hu := by
    rw [← v.len_cut, v.cut_ink hu, Cut.len_mul hu le_rfl,
      Ob.len_full, (h.system A).rk, mul_one]
  reg hu := by
    rw [v.reg, v.cut_ink hu.le]
    exact h.old hu
  deg hu := by
    rw [v.deg, v.cut_ink hu.le, hu.deg_mul_full h.anchor, h.r, h.d]
    ring

end Tail.View

variable [V.Strict] [W.Dense] {F : W.Map V}

section
variable (h A A' P F)
structure Relay where
  v : Tail.View (h.system A) P
  w : P.View A'
  good : w.Exact
  via : (v.paint.comparison w).Via F
end

namespace Relay
variable (r : Relay A A' h P F)

/-- Generic alias, already provided by Via. -/
def twist (x) := V.η.arr (r.via.iso x)

theorem src (x) : (r.twist x).src = fiber A F x :=
  (r.via.link x).iso_on.src

theorem tgt (x) : (r.twist x).tgt = A'.host x :=
  (r.via.link x).iso_on.tgt

theorem iso (x) : (r.twist x).Iso := (r.via.link x).isIso

theorem twist_mul (x y) : r.twist (x*y) = r.twist x * r.twist y := by
  rwₒ [twist, r.via.mul, V.η.arr_mul, twist, twist]

theorem twist_full (x) : (r.twist x).map (limitCut A F x) = A'.top x := by
  rw [limitCut, Arr.map_full (r.src x), (r.iso x).epi.im, r.tgt]

def read (x) (u : V.G.Cut) : P.Cut x := r.w.back x ((r.twist x).map u)

theorem cut_read (x u) : r.w.cut (r.read x u) = (r.twist x).map u :=
  r.good.cut_back (by rw [Anchors.top, ← r.tgt x]; exact Arr.map_le_full ..)

variable {u : V.G.Cut}

theorem typed (hu : u ≤ limitCut A F x) : u ≤ (r.twist x).src.full := by
  rw [r.src]
  exact hu

theorem inf (x u z) :
    r.read x (u ⊓ z) = r.read x u ⊓ r.read x z :=
  r.w.injective (by rw [r.w.inf, r.cut_read, r.cut_read, r.cut_read,
    (r.iso x).mono.map_inf])

theorem sup (x u z) : r.read x (u ⊔ z) = r.read x u ⊔ r.read x z :=
  r.w.injective (by rw [r.w.sup, r.cut_read, r.cut_read, r.cut_read, Arr.map_sup])

theorem length (hu : u ≤ limitCut A F x) : len (r.read x u) = len u := by
  rw [← r.w.len_cut, r.cut_read, (r.iso x).mono.len_map (r.typed hu)]

theorem left (x) (hu : u ≤ limitCut A F y) :
    r.read (x*y) (limitCut A F x * u) = P.left x (r.read y u) :=
  r.w.injective (by rw [r.w.left, r.cut_read, r.cut_read, r.twist_mul,
    Arr.map_mul_cut (r.typed le_rfl) (r.typed hu), r.twist_full])

theorem right (y) (hu : u ≤ limitCut A F x) :
    r.read (x*y) (u * limitCut A F y) = P.right (r.read x u) y :=
  r.w.injective (by rw [r.w.right, r.cut_read, r.cut_read, r.twist_mul,
    Arr.map_mul_cut (r.typed hu) (r.typed le_rfl), r.twist_full])

theorem reg (hu : V.Reg (image A F x) u) : P.Reg (r.read x u) :=
  r.good.reg _ (by rw [r.cut_read]; exact hu.map (A'.bundle x) (r.via.on x))

theorem deg (hu : V.Reg (image A F x) u) : P.deg (r.read x u) = V.deg (image A F x) u := by
  rw [← r.w.deg (r.reg hu), r.cut_read]
  exact hu.deg_map_of_iso (r.via.on x) (r.via.isIso x)

theorem surj {q : P.Cut x} (hq : P.Reg q) :
    ∃ u, V.Reg (image A F x) u ∧ r.read x u = q :=
  ⟨(r.twist x).comap (r.w.cut q), (r.w.reg hq).comap (bundle_image ..) (r.via.on x),
    r.w.injective (by rw [r.cut_read, (r.iso x).epi.map_comap (by rw [r.tgt]; exact r.w.le q)])⟩

theorem ink {p} (hp : p ≤ A.top x) : r.read x (F.g.cut p) = r.v.ink x p :=
  r.w.injective (by rw [r.cut_read]; exact r.via.cut hp)

def mirror : Mirror R A F where
  cut x u := r.v.cut (r.read x u)
  limit _ := r.v.bound _
  inf _ _ := by rw [r.inf, r.v.inf]
  sup _ _ := by rw [r.sup, r.v.sup]
  len_cut hu := by rw [r.v.len_cut, r.length hu]
  keep hu := r.v.keep (r.reg hu)
  surj {x _} hw := by
    obtain ⟨q,hq,rfl⟩ := r.v.surj_reg (x := x) hw
    obtain ⟨u,hu,rfl⟩ := r.surj hq
    exact ⟨_, hu, rfl⟩
  deg hu := by rw [← r.v.deg, r.deg hu]
  left x hu := by rw [r.left x hu, r.v.left]
  right y hu := by rw [r.right y hu, r.v.right]
  old hw := by rw [r.ink hw, r.v.cut_ink hw]

end Relay

/-- Integrate the retained lattice. For arbitrary covering anchors obtain
a ready, upper carpet. For any exact presentation of it, obtain a coherent
extension with mirror, sending old anchors up to isomorphism to the
presentation anchors. -/
public theorem Retention.Good.integrate
    [ComparisonTheory] [W.Trimmed] [W.G.FreeShape]
    (h : R.Good) (covers : A.Covers) :
    ∃ P : Carpet (studio I), P.Ready ∧ P.Upper ∧
      ∀ (V : Coh) [V.Strict] [V.Metric] (A' : V.Anchors I) (w : P.View A'), w.Exact →
        ∃ F : W.Map V, Nonempty (Mirror R A F) ∧
          ∀ x, ∃ f, (f :ₒ image A F x ⟶ A'.bun x) ∧ f.Iso := by
  let v := (h.system A).view
  refine ⟨_, v.ready_upper.1, v.ready_upper.2, ?_⟩
  intro V _ _ A' w hw
  obtain ⟨F,⟨via⟩⟩ := ComparisonTheory.extend (v.paint.comparison w) covers
  exact ⟨F, ⟨Relay.mirror ⟨v,w,hw,via⟩⟩, fun x => ⟨_, via.on x, via.isIso x⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Split

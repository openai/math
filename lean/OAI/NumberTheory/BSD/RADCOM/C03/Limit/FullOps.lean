module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FullCut
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.AdmOps
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Operations on full-rank cuts
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace BLink.FullCut

variable [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]
variable {a b : L.BLink} {F H : ∀ i, (W i).C.Cut} {G K : V.C.Cut}

theorem incl (h : a.FullCut F G) :
    h.sub.Arr a (fun i => (a.src i).incl (F i)) (a.tgt.incl G) := by
  rw [← h.full_tgt.incl]
  exact (BLink.Arr.incl h.sub a rfl (h.full_src.mono fun _ p => p.below)).congr
    (h.full_src.mono fun _ p => p.incl)

theorem image [∀ i, (W i).Metric] {f g} (h : a.Arr b f g)
    (m : ∀ᶠ i in U, (f i).Mono)
    (e : ∀ᶠ i in U, ((W i).η.arr (f i)).Epi) :
    b.FullCut (fun i => (f i).im) g.im := by
  have full := ((b.bundle_src.and h.host).and e).mono fun _ p =>
    p.1.1.fullCut_im p.1.2.tgt p.2
  let u := fun i => (f i).into ((b.src i).incl (f i).im)
  have on : ∀ᶠ i in U, u i :ₒ a.src i ⟶ (b.src i).sub (f i).im := by
    filter_upwards [h.host] with i t; unfold u; wt
  have iso : ∀ᶠ i in U, (u i).Iso := by
    filter_upwards [m, h.host, full] with i n t z
    exact Arr.iso_into n (by wt) (by wt) (Ob.im_incl z.le).symm
  obtain ⟨K, k⟩ := total_of_adm full (a.adm.of_iso ((on.and iso).mono fun _ p => ⟨_, p⟩))
  have v := a.arr_self k.sub on
  have eq := (k.incl.comp v).eq_of h (by
    filter_upwards [h.host, full] with i t z
    exact Arr.comp_into (by wt) (by wt) (Ob.im_incl z.le).ge)

  rw [← eq, (v.iso iso).epi.im_comp (v.tgt.trans (by rfl)), Ob.im_incl k.le]
  exact k

omit [∀ i, (W i).Strict] [V.Strict] in
theorem congr₂ (h : a.FullCut F G) (ev : ∀ᶠ i in U, F i = H i) (e : G = K) :
    a.FullCut H K :=
  e ▸ h.congr ev

theorem full (a : L.BLink) :
    a.FullCut (fun i => (a.src i).full) a.tgt.full := by
  refine (of_below (b := a) (a := a) rfl (a.bundle_src.mono fun _ b => b.below)).congr₂ ?_ ?_
  · filter_upwards [a.bundle_src] with i x
    rw [incl_self _ x, Ob.im_id]
  · rw [incl_self _ a.bundle_tgt, Ob.im_id]

theorem box (h : a.FullCut F G) (k : b.FullCut H K) :
    (a.plus b).FullCut (fun i => (a.src i).box (b.src i) (F i) (H i))
      (a.tgt.box b.tgt G K) := by
  have aux {S : Coh} [S.Strict] {A B X Y} (x : S.FullCut A X) (y : S.FullCut B Y) :
      (S.incl (A.sub X ⊞ B.sub Y) (A ⊞ B)).im = A.box B X Y := by
    rw [x.below.incl_plus y.below, Arr.im_plus, x.im_incl, y.im_incl]; simp
  exact (of_below (b := h.sub.plus k.sub) (a := a.plus b) rfl
    ((h.full_src.and k.full_src).mono fun _ p => p.1.below.plus p.2.below)).congr₂
    ((h.full_src.and k.full_src).mono fun _ p => aux p.1 p.2)
    (aux h.full_tgt k.full_tgt)

theorem mul (h : a.FullCut F G) (k : b.FullCut H K) :
    (a * b).FullCut (F * H) (G * K) := by
  have aux {S : Coh} [S.Strict] {A B X Y} (x : S.FullCut A X) (y : S.FullCut B Y) :
      (S.incl (A.sub X * B.sub Y) (A * B)).im = X * Y := by
    rw [x.below.incl_mul y.below, Arr.im_mul, x.im_incl, y.im_incl]
  exact (of_below (b := h.sub * k.sub) (a := a * b) rfl
    ((h.full_src.and k.full_src).mono fun _ p => p.1.below.mul p.2.below)).congr₂
    ((h.full_src.and k.full_src).mono fun _ p => aux p.1 p.2)
    (aux h.full_tgt k.full_tgt)

theorem comap_incl (h : a.FullCut F G) (k : a.FullCut H K)
    (l : ∀ᶠ i in U, F i ≤ H i) :
    k.sub.FullCut (fun i => ((a.src i).incl (H i)).comap (F i))
      ((a.tgt.incl K).comap G) := by
  have aux {S : Coh} [S.Strict] {A X Y} (x : S.FullCut A X) (y : S.FullCut A Y)
      (le : X ≤ Y) :
      (S.incl (A.sub X) (A.sub Y)).im = (A.incl Y).comap X := by
    rw [← ((x.below_iff y).mpr le).comap_im y.below, x.im_incl, y.incl]
  have both := (h.full_src.and k.full_src).and l
  exact (of_below (b := h.sub) (a := k.sub) rfl
    (both.mono fun _ p => (p.1.1.below_iff p.1.2).mpr p.2)).congr₂
    (both.mono fun _ p => aux p.1.1 p.1.2 p.2)
    (aux h.full_tgt k.full_tgt (h.mono k l))

end BLink.FullCut
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

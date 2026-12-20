module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Right
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR Filter Topology
universe u
open MeasureTheory

theorem uniform {G : QGroup} {ι : Type*} {F : Filter ι}
    {p : ι → Z G → Prop} (h : ∀ z : ZSeq G ι, ∀ᶠ i in F, p i (z i))
    {s : Set (Z G)} (hs : IsCompact s) :
    ∀ᶠ i in F, ∀ z ∈ s, p i z := by
  have ex i : ∃ z ∈ insert 1 s, p i z → ∀ w ∈ s, p i w := by
    by_cases e : ∀ w ∈ s, p i w
    · exact ⟨1,Set.mem_insert ..,fun _ => e⟩
    · push Not at e
      obtain ⟨w,h,n⟩ := e
      exact ⟨w, Set.mem_insert_of_mem _ h, fun p => (n p).elim⟩
  choose z m b using ex
  exact (h ⟨z, _, hs.insert _, m⟩).mono b

theorem affine {G : QGroup} (P : Profile G) {g : Z G → ℝ} (hg : Continuous g)
    (a b : ℝ) :
    ∫ z, (g z + a + b * z.R) * P z ∂kappa G =
      (∫ z, g z * P z ∂kappa G) + a * P.mass + b * P.comass := by
  have i : Integrable (fun z => g z * P z) (kappa G) := by
    refine (P.weight _ hg.norm (fun _ => norm_nonneg _)).integrable.mono'
      (hg.measurable.mul P.measurable).aestronglyMeasurable
      (.of_forall fun z => ?_)
    change ‖g z * P z‖ ≤ ‖g z‖ * P z
    rw [norm_mul, Real.norm_of_nonneg (P.nonneg z)]
  simp only [add_mul, mul_assoc]
  have j : Integrable (fun z => g z * P z + a * P z) (kappa G) := i.add (P.integrable.const_mul _)

  rw [integral_add j (P.integrable_R.const_mul b),
      integral_add i (P.integrable.const_mul a), integral_const_mul, integral_const_mul]
  rfl

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}
variable {p : Spool L.toUltra} {Φ : CoreAction W G} {c : ι → ℝ}
variable {S : D.C.Ob} {ρ : ℝ} {P : Profile G}
local notation "ℓ" => p.loom Φ c S ρ P
namespace Arena

local notation "M" => (ρ * P.mass)
local notation "N" => (ρ * P.comass)

structure Offset (a : Arena L G) (p : Spool L.toUltra) (ρ : ℝ) (P : Profile G)
    (l b d : ι → ℝ) : Prop where
  vert (z : ZSeq G ι) : ∀ᶠ i in U,
    len (a.g z i).lo = l i ∧
    W.deg (a.host i) (a.g z i).lo = b i + d i * (z i).R
  slot : ∀ᶠ i in U,
    W.deg (p.src i * a.host i) (a.h i).lo =
      l i * W.d (p.src i) + b i * (ρ * P.mass) + d i * (ρ * P.comass)

variable {a : Arena L G}
variable {Y : ι → W.G.Cut} {v : ZSeq G ι → ι → W.G.Cut} {w : ι → W.G.Cut} {x y : D.G.Cut}
variable {l b d : ι → ℝ}

theorem vert [Φ.Basic] (ha : a.Valid p c) (o : a.Offset p ρ P l b d)
    (s : a.Scan p Φ Y v w) (z : ZSeq G ι) (r : (a.j z).Recover (v z) x) :
    ∀ᶠ i in U,
      let Z := Φ.tr (a.white i) (Y i) (z i)
      len (Y i) - l i = len (v z i) ∧ W.Reg (a.host i) Z ∧
      W.deg (a.host i) Z = W.deg ((a.j z).src i) (v z i) + b i +
        (d i - (len (Y i) - l i) * c i) * (z i).R := by
  filter_upwards [o.vert z, ha.sat z, ha.host z, ha.src z, s.code, s.tr z, r.ev]
    with i o sat host src code tr reg
  dsimp only
  rw [← host] at o ⊢
  rw [tr, ← code.core.len_tr (z i), tr]
  rw [src, shifted] at reg ⊢
  rw [Place.reg_shift] at reg
  rw [sat.eta.len_pull reg.le, o.1, add_sub_cancel_right]
  refine ⟨rfl, sat.reg_pull reg, ?_⟩
  rw [sat.deg_pull reg, o.2, Place.deg_shift _ _ reg]
  rw [place_weight]
  ring

theorem seat (ha : a.Valid p c) (o : a.Offset p ρ P l b d)
    (s : a.Scan p Φ Y v w) (r : a.k.Recover w y) :
    ∀ᶠ i in U,
      let B := p.src i * a.host i
      let Z := p.hat i (a.white i) (Y i)
      W.Reg B Z ∧ W.deg B Z = W.deg (a.k.src i) (w i) +
        (l i * W.d (p.src i) + b i * M + d i * N) := by
  filter_upwards [o.slot, ha.sat_t, ha.site, ha.src_t, s.hat, r.ev]
    with i o sat site src ht reg
  dsimp only
  rw [src] at reg
  rw [ht, ← o, ← site, src]
  exact ⟨sat.reg_pull reg, sat.deg_pull reg⟩

variable {f : Z G → ℝ}
variable [Φ.Basic] (hp : p.Valid Φ c S ρ P)
include hp

theorem bound (ha : a.Valid p c) (o : a.Offset p ρ P l b d)
    (h : a.Sync p Φ x y) (hf : Continuous f)
    (e : ∀ z, D.deg (a.vertical z) x = f (z.lim U)) :
    D.deg a.slot y ≤ (ℓ).invoice (len x) f := by
  obtain ⟨Y,v,w,s,r,j⟩ := h
  let q i := len (Y i) - l i
  have lim : Tendsto q U (𝓝 (len x)) :=
    (r 1).cut.len.congr' ((vert ha o s 1 (r 1)).mono fun _ e => e.1.symm)
  let I := ρ * ∫ z, f z * P z ∂kappa G
  rw [← ha.tgt_t]
  change _ ≤ len x * D.d S + I
  suffices h : ∀ ε : ℝ, 0 < ε → D.deg a.k.tgt y ≤ len x * D.d S + I + ε * M by
    have lim' : Tendsto (fun ε : ℝ => len x * D.d S + I + ε * M) (𝓝[>] 0)
        (𝓝 (len x * D.d S + I)) := by
      simpa only [id_eq, zero_mul, add_zero] using
        (((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).mul_const M).const_add
          (len x * D.d S + I)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact ge_of_tendsto lim' (mem_of_superset self_mem_nhdsWithin h)
  intro ε pos
  refine le_of_tendsto_of_tendsto j.lim
    (((lim.mul_const _).add_const _).add_const _) ?_
  have unif : ∀ᶠ i in U, ∀ z ∈ closure P.support,
      let Z := Φ.tr (a.white i) (Y i) z
      W.Reg (a.host i) Z ∧ W.deg (a.host i) Z ≤
        f z + (ε + b i) + (d i - q i * c i) * z.R := by
    refine uniform ?_ P.isCompact_closure_support
    intro z
    have cmp := (r z).lim.eventually_lt
      (((hf.tendsto _).comp (z.tendsto U)).add_const ε)
      (by rw [ha.tgt, e]; exact lt_add_of_pos_right _ pos)
    filter_upwards [vert ha o s z (r z), cmp] with i v c
    refine ⟨v.2.1,v.2.2.le.trans ?_⟩
    rw [← add_assoc (f _)]
    exact add_le_add (add_le_add c.le le_rfl) le_rfl
  filter_upwards [seat ha o s j, s.code, ha.bundle, ha.eta, unif] with i k code B E bd
  have cap := (hp.indu i).bound code B E k.1
    ((hf.add continuous_const).add (continuous_const.mul Z.continuous_R)) bd
  simp only [Pi.add_apply, Pi.mul_apply] at cap
  rw [k.2, affine P hf, hp.d] at cap
  unfold q at cap
  unfold q I
  linear_combination cap

variable [Φ.Scaling]

theorem Pure.offset (ha : a.Pure p Φ c) (H : Part L) :
    ∃ l b d, (a.right H).Offset p ρ P l b d := by
  refine ⟨fun i => len (a.g 1 i).lo * W.r (H.src i),
          fun i => len (a.g 1 i).lo * W.d (H.src i),
          fun i => W.deg (a.host i) (a.g 1 i).lo * W.r (H.src i), ?_, ?_⟩
  · intro z
    simp only [right, g]
    filter_upwards [ha.sat z, H.b.bundle_src, ha.lo.code z, ha.lo.code 1, ha.lo.tr z]
      with i sat u k c t
    rw [lo_rhs sat u, k.reg.deg_mul_full u, Cut.len_mul k.le le_rfl,
        ← t, c.core.len_tr, c.deg_tr]
    refine ⟨rfl, ?_⟩
    ring
  · simp only [right, Arena.h]
    filter_upwards [ha.host 1, ha.hat, H.b.bundle_src, ha.lo.code 1] with i host hat u c
    rw [lo_rhs hat.sat u, hat.lo, host, ← mul_assoc,
        ((hp.indu i).reg c).deg_mul_full u, (hp.indu i).length c, (hp.indu i).deg c,
        (hp.indu i).rank]
    ring

variable [FreeUl U] [D.Here] [Pack.Theory.{u}]

public theorem Sync.invoice (ha : a.Pure p Φ c) {H : Part L}
    (h : (a.right H).Sync p Φ x y) (hf : Continuous f)
    (e : ∀ z, D.deg (a.vertical z * H.tgt) x = f (z.lim U)) :
    D.deg (a.slot * H.tgt) y ≤ (ℓ).invoice (len x) f :=
  let ⟨_,_,_,o⟩ := ha.offset hp H
  bound hp (ha.toValid.right H) o h hf e

end Arena
end OAI.NumberTheory.BSD.RADCOM.Renew

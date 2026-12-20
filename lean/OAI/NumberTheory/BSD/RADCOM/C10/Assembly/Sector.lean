module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Backdrop
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Display
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Request
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Payoff
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval

/-!
# Sector geometry

Recognition of the arena interval as a pattern. Each record
lane produces a patched interval; the full pair of endpoints
is their sum; and the sub-squares are painted. The slice pull
of a letter lane is the lower endpoint plus the lane upper.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Arena
open Sheet Gallery Ends Ob Cut Arr OAI.NumberTheory.HeckeWeil.AR

variable {G : Sheet} {J R Λ : Type}

@[expose] public def axis {N : Sheet} {Φ : N.Map G} [Finite Λ]
    (A : Arena Φ J R Λ) : R × Bool ↪ J × Bool where
  toFun x := (if x.2 then A.R' x.1 else A.L x.1, x.2)
  inj' := by
    rintro ⟨r,b⟩ ⟨t,c⟩ h
    obtain rfl : b = c := congrArg Prod.snd h
    congr 1
    cases b
    · exact A.L.injective (congrArg Prod.fst h)
    · exact A.R'.injective (congrArg Prod.fst h)

namespace Valid

variable {s : Kit} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
  [Fintype J] [Fintype Λ] (g : Gallery Φ) (A : Arena Φ J R Λ)

private noncomputable def cap (i : Λ) (u : s.N.Cut) : Ends G.Cut :=
  (g.record (A.π i) A.record).withCut (A.y.cut u)

private noncomputable def wing (i : Λ) : Ends G.Cut :=
  cap g A i (A.E.inc i).im

variable {g A} (h : A.Valid g.backdrop)
include h

local notation "X" => g.base (J × Bool)
local notation "emb(" i ")" => Function.Embedding.trans
  (Equiv.toEmbedding (A.laneMatch.place i)) A.axis

open scoped Classical

private theorem wingFits (i) (hr : A.record.Fits (A.π i)) :
    (wingBag (A.π i) A.record.l).Fits emb(i) := by
  have sq (r b) : emb(i) (r,b) = Wire.duo (A.L r) (A.π i (A.L r)) b := by
    rw [h.active i hr]
    cases b <;> rfl
  have mk (r) :
      wingToken (A.π i) A.record.l (A.L r) = Token.mark emb(i) r := by
    rw [wingToken, h.success i hr, Token.mark]
    congr 1
    exact DFunLike.ext _ _ fun b => (sq r b).symm
  constructor
  · exact fun r => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, mk r⟩
  · intro r b t ht hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    rw [sq] at hu
    obtain ⟨c,hc⟩ := hu
    obtain rfl : c = b := congrArg Prod.snd hc
    have hj : j = A.L r := by
      cases c
      · exact congrArg Prod.fst hc
      · exact (A.π i).injective (congrArg Prod.fst hc)
    rw [hj, mk]

private theorem direct : Direct A.y.src (fun i => (A.E.inc i).im) := by
  rw [h.src]; exact A.E.direct

variable [G.PureRects]

private theorem patch [Fintype R] (i : Λ) {u} (hu : u ≤ (A.E.inc i).im) :
    g.Patch emb(i) A.y u (cap g A i u) := by
  refine ⟨hu.trans (h.direct.le i), ?_⟩
  by_cases hr : A.record.Fits (A.π i)
  · exact ⟨_, h.wingFits i hr, by rw [cap, g.record_eq_tile hr]⟩
  · have fits := (Bag.fits_center R).transport emb(i) (Equiv.refl _)
        (b := emb(i)) (fun _ _ => rfl)
    exact ⟨_, fits.insert_empty, by rw [cap, g.record_miss hr,
      g.tile_of_empty (Finset.mem_insert_self ..)]⟩

private theorem focus {i u} (hu : u ≤ (A.E.inc i).im)
    {f : Λ → G.Cut} (hf : ∀ j, f j ≤ (X).full) :
    (Finset.univ.sup fun j => f j * A.y.cut (A.E.inc j).im) ⊓
      ((X).full * A.y.cut u) = f i * A.y.cut u := by
  have d := h.direct.transport (Y := X * A.y.tgt) (fun v => (X).full * A.y.cut v)
    (by simp) (by rw [A.y.cut_full, full_mul])
    (fun a b _ _ => by rw [A.y.cut_sup, mul_sup_cut])
    (fun a b _ _ => by rw [A.y.cut_inf,
      mul_inf_cut le_rfl (A.y.cut_le_full a) (A.y.cut_le_full b)])
  have hl := A.y.cut_mono hu
  have le := mul_le_mul_right hl (X).full
  rw [← inf_eq_right.mpr le, ← inf_assoc, d.sup_inf _ i,
    mul_inf_mul_cut (hf i) le_rfl (A.y.cut_le_full _) (A.y.cut_le_full _),
    inf_eq_left.mpr (hf i), inf_eq_right.mpr hl]
  exact fun j => mul_le_mul_left (hf j) _

private theorem cap_hi {i u} (hu : u ≤ (A.E.inc i).im) :
    A.s.hi ⊓ ((X).full * A.y.cut u) = (cap g A i u).hi := by
  rw [h.hi]
  exact h.focus hu (fun j => (g.valid_record (A.π j) A.record).hi)

private theorem cap_lo {i u} (hu : u ≤ (A.E.inc i).im) :
    A.s.lo ⊓ (cap g A i u).hi = (cap g A i u).lo := by
  rw [← h.cap_hi hu, ← inf_assoc, inf_eq_left.mpr A.s.lo_le_hi, h.lo]
  exact h.focus hu (fun j => (g.valid_record (A.π j) A.record).lo)

private theorem pull_sub (i v) :
    A.s.pull (A.sub g.backdrop i v) =
      A.s.lo ⊔ (cap g A i ((A.E.inc i).map v)).hi := by
  rw [Arena.sub, g.slots_base, h.slice.pull_push', inf_comm, sup_comm,
    h.cap_hi (map_le_im ..)]

private theorem pull_inc (i) :
    A.s.pull (A.lane.inc i).im = A.s.lo ⊔ (wing g A i).hi := by
  rw [← h.sub_full, h.pull_sub, map_full (A.E.inc_on i).src]; rfl

private theorem wing_mass (i) :
    (wing g A i).mass = A.laneMatch.wt i := by
  have eq := len_val A.s.lo (wing g A i).hi
  have le : (A.lane.inc i).im ≤ A.s.obj.full := by
    rw [h.obj, ← A.lane.tgt_inc i]; exact im_le_full _
  have low : A.s.lo ⊓ (wing g A i).hi = (wing g A i).lo := h.cap_lo le_rfl
  rw [← h.pull_inc, h.slice.len_pull le, low, len_im, (A.lane.mono_inc i).len_eq,
    A.lane.src_inc] at eq
  change _ = (A.lane.part i).rk
  unfold mass
  linarith

omit [G.PureRects] in
private theorem mix_eq : mix (wing g A) = ⟨A.s.lo, A.s.hi⟩ :=
  Ends.ext h.lo.symm h.hi.symm

variable [Fintype R]

private theorem layout :
    g.Layout (fun i => emb(i)) A.y A.laneMatch.wt (fun i => (A.E.inc i).im) (wing g A) :=
  ⟨fun i => h.patch i le_rfl, h.direct.indep, h.wing_mass⟩

public theorem frame :
    g.Frame A.axis A.laneMatch A.y A.s A.lane.total where
  pattern := ⟨_,_,h.layout,h.mix_eq⟩
  slice := h.slice
  host := by rw [h.host, slots_base, base_mul]
  obj := h.obj
  rk := h.rk

variable [Nonempty J] [Nonempty R] [s.Law] [G.Complete]

public theorem sub_paint (i v) :
    ∃ e, g.Paint A.axis A.y (fun _ : Unit => A.laneMatch.place i) (fun _ => e.mass) e ∧
      A.s.pull (A.sub g.backdrop i v) = A.s.lo ⊔ e.hi ∧ A.s.lo ⊓ e.hi = e.lo :=
  ⟨cap g A i ((A.E.inc i).map v),
    Pattern.paint (Pattern.single (h.patch i (map_le_im ..))),
    h.pull_sub i v, h.cap_lo (map_le_im ..)⟩

open C11 Variation
variable [s.CostLimit] [G.Linear KB] [DecidableEq R]
  {gd : Guard G} {w : Quat A.lane.total (R × Bool)} {d : w.Display}
  (pass : g.S.Pass s.beta gd A.axis A.y A.s (g.d.P.mean A.laneMatch) d)

include pass

public theorem lane_degree (i) :
    w.letter.row.deg (A.lane.inc i).im = A.laneMatch.wt i • g.d.P.centered A.laneMatch i := by
  obtain ⟨v,hv,he⟩ := h.layout.lift
  have lo : (g.ends A.y (mix v)).lo = A.s.lo := by
    rw [g.ends_mix, funext he, h.mix_eq]
  have pull : A.s.pull (A.lane.inc i).im =
      (g.ends A.y (mix v)).lo ⊔ (g.ends A.y (v i)).hi := by
    rw [lo, he, h.pull_inc]
  have reg : w.letter.row.Reg (A.lane.inc i).im := by
    rw [pass.reg, pull]
    exact ⟨(im_le_full _).trans (by rw [A.lane.tgt_inc]),
      ((g.shows _ _).sup (g.shows _ _)).ok A.axis⟩
  rw [pass.degree reg, pull, ← lo, g.tag hv, PairData.centered, _root_.smul_sub,
    len_im, (A.lane.mono_inc i).len_eq, A.lane.src_inc]
  rfl

end Valid

end OAI.NumberTheory.BSD.RADCOM.C10.Arena

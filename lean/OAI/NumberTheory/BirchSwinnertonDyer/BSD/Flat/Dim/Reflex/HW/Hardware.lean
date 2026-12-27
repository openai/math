module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.KV.KV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.SlotPrice

/-!
Single worker hardware.

The slot layer left ROM terminals exposed. Close using consistency hardware
(one tag), checking both ROM and the packet rule. Assemblies are kernels
on slot descriptors and colors, plus I/O bit terminals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.HW

open Function Fintype Plate _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream
open scoped Classical

set_option synthInstance.maxSize 8192

variable (p : Params)

abbrev Clip := Bool × p.Worker × CableLocal p
abbrev Terminal := Jack p ⊕ Clip p

abbrev Frame := p.Low → p.Offset → Bool
abbrev Bus := Terminal p → Frame p
abbrev File := Slot p → Desc p
abbrev Ink := Site p → Color p
abbrev Store := Key p → KV.Answer

abbrev Input := (Bus p × Ink p × Store p) × File p

abbrev Loads := ∀ i, Payload p (cap p i)
abbrev Quiz := ∀ i, Query p (cap p i)
abbrev QIx := Σ i, Fin (count p (cap p i))

/-- Chunk index for splitting q-bit packets into h-bit records. -/
abbrev Chunk := Fin (p.q / p.h + 1)
abbrev RIx := Option (Site p) × Chunk p

def width := p.h * hpow p.n p.a
def price := p.P * hpow p.n (3*p.a)

def storeBits := card (Key p) * 2
def inkBits := card (Site p) * (2*p.h)
def fileBits := card (Slot p) * descSize p
def busBits := card (Terminal p) * p.Q
def base := busBits p + (inkBits p + storeBits p) + ∑ i, cap p i * fee p


structure Adequate : Prop extends SlotOK p where
  ports (i) : Allowed p (cap p i)
  chunks : p.q / p.h + 1 ≤ 2^p.h
  widthFit : (2*p.h+p.h) + p.h + p.h/4 + 3 ≤ width p
  countFit : card (RIx p) + card (Key p) + card (QIx p) ≤ 2^p.h
  pay : base p + 2^p.h * (512*(p.h+width p+2)) ≤ price p
  space : card (LitLocal p) * p.Q + (inkBits p + (storeBits p + fileBits p)) ≤ p.instrRows * p.H

lemma frameBox : Box p.Q (Frame p) := by
  simpa [Params.Q, Frame, Params.q, Params.w, Params.Low, Params.Offset] using
    (Box.bool.fun_type p.Offset).fun_type p.Low

lemma storeBox : Box (storeBits p) (Store p) :=
  (Box.bool.prod Box.bool).fun_type _

lemma inkBox : Box (inkBits p) (Ink p) := (Box.fin _).fun_type _

lemma fileBox : Box (fileBits p) (File p) := box_desc.fun_type _

def bundle : Frame p ≃ p.Bundle := Equiv.arrowCongr (Equiv.refl _) p.pack

/-- Raw frame to pin packets. -/
def blocks : Frame p ≃ (WordPage p → p.Packet) :=
  (bundle p).trans (Equiv.ofBijective Strip.pinBlock (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨Strip.pinBlock_inj, ?_⟩
    conv_rhs => rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    simp [Params.Bundle, Params.Low, Params.q, ← pow_mul, mul_comm]))

lemma blocks_wired : Wired (blocks p) := by
  refine .pi (fun i ↦ .pi (fun l ↦ ?_))
  change Wired (fun x ↦ Strip.payload (Strip.ofPin (bundle p x)) (i.val*p.q+l))
  unfold Strip.payload

  simp only [show ∀ b : p.Bundle, Strip.len (Strip.ofPin b) = fun _ ↦ p.w from fun _ ↦ rfl]
  cases locate (fun _ : p.Lane ↦ p.w) (i.val*p.q+l)
  · exact .const _
  · suffices ∀ u j, Wired (fun x : Frame p ↦ (p.pack (x u)).getLsbD j) from this _ _
    intro u j
    by_cases h : j < p.w
    · convert ((Wired.id (α := Frame p)).app u).app (p.bitIndex.symm ⟨j,h⟩) using 1
      funext x
      exact p.pack_w _ ⟨j,h⟩
    · convert Wired.const false using 1
      funext x
      exact BitVec.getLsbD_of_ge _ _ (by omega)

variable {p}

def slice (x : p.Packet) (i : Chunk p) (j : Fin p.h) :=
  if h : i.val*p.h+j < p.q then x ⟨_,h⟩ else false

lemma slice_wire (i : Chunk p) : Wired (fun x ↦ slice x i) := by
  refine .pi fun j ↦ ?_
  unfold slice
  split
  · exact Wired.id.app _
  · exact .const _

lemma slice_inj : Injective (slice (p := p)) := by
  intro x y e
  funext i
  have pos : 0 < p.h := Nat.pow_pos (by decide)
  simpa [slice,Nat.div_add_mod'] using congrFun
    (congrFun e ⟨i.val / p.h, Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)⟩)
    ⟨i.val % p.h, Nat.mod_lt _ pos⟩

def records (c : Ink p) (z : Site p → p.Packet) :
    RIx p → (Color p × Chunk p) × (Fin p.h → Bool)
  | (none,i) => ((0,i),slice (blank p) i)
  | (some s,i) => ((c s,i),slice (z s) i)

lemma records_ok (c : Ink p) (z) : KV.Agree (records c z) ↔ Mural c z := by
  constructor
  · intro h
    constructor
    · intro s e
      exact slice_inj (funext fun i ↦ h (some s,i) (none,i) (by simp [records,e]))
    · intro s t e
      exact slice_inj (funext fun i ↦ h (some s,i) (some t,i) (by simp [records,e]))
  · intro h
    obtain ⟨f,b,h⟩ := h.decoder
    rintro ⟨_|_,i⟩ ⟨_|_,j⟩ <;> simp only [records,Prod.mk.injEq, ← b, h] <;>
      rintro ⟨e,rfl⟩ <;> first | rfl | rw [e]


def sheets (b : Bus p) (l : Loads p) : Site p → p.Packet
  | .inl (.inl (j,w)) => blocks p (b (.inl j)) w
  | .inl (.inr ⟨i,a⟩) => l i a
  | .inr (d,v,s,w) => blocks p (b (.inr (d,v,s))) w

lemma wires {α} [View α] {c : α → Ink p} {b : α → Bus p} {l : α → Loads p}
    (wc : Wired c) (wb : Wired b) (wl : Wired l) :
    Wired (fun a ↦ records (c a) (sheets (b a) (l a))) := by
  refine .pi ?_
  rintro ⟨_|s,i⟩
  · exact .const _
  change Wired (fun a ↦ ((c a s,i),slice (sheets (b a) (l a) s) i))
  refine .pair (.pair (wc.app _) (.const _)) ((slice_wire i).comp ?_)
  rcases s with (⟨j,w⟩|⟨i,P⟩) | ⟨d,v,s,w⟩
  · exact ((blocks_wired p).comp (wb.app _)).app _
  · exact (wl.app _).app _
  · exact ((blocks_wired p).comp (wb.app _)).app _

abbrev State (p : Params) := Input p × Loads p × Quiz p

variable (s : ∀ i, Sorter p (cap p i))

def raw (t : State p) :=
  ∏ i, tensor (s i) (t.1.2 i, t.2.1 i, t.2.2 i)

lemma raw_easy (e : ∀ i, Easy (cap p i * fee p) (tensor (s i))) :
    Easy (base p) (raw s) := by

  have b := ((frameBox p).fun_type (Terminal p)).prod ((inkBox p).prod (storeBox p))
  let W := Wired.id (α := State p)
  unfold base busBits
  convert (b.easy.tensor (Easy.pi e)).pull
    (W.fst.fst.pair (.pi fun i ↦ (W.fst.snd.app i).pair
      ((W.snd.fst.app i).pair (W.snd.snd.app i))))
    (.pair (.pair Wired.id.fst (.pi fun i ↦ (Wired.id.snd.app i).fst))
      (.pair (.pi fun i ↦ (Wired.id.snd.app i).snd.fst)
        (.pi fun i ↦ (Wired.id.snd.app i).snd.snd)))
    (fun _ ↦ rfl) using 1
  funext t
  exact (one_mul _).symm

def localKernel (a : Input p) :=
  ∑ lq : Loads p × Quiz p,
    if Mural a.1.2.1 (sheets a.1.1 lq.1) then
      raw s (a,lq) * ∏ j : QIx p, KV.sign (a.1.2.2 (lq.2 j.1 j.2))
    else 0

lemma tagged (e : ∀ i, Easy (cap p i * fee p) (tensor (s i))) (A : Adequate p) :
    Tagged p.h (width p) (price p) (localKernel s) := by
  let W := Wired.id (α := State p)
  have h := KV.rule (0,0) (fun _ ↦ false) (Classical.ofNonempty : Key p)
    ((Box.fin _).thin.prod (Thin.fin A.chunks)) (Box.bits _).thin A.key
    A.widthFit A.countFit (wires W.fst.fst.snd.fst W.fst.fst.fst W.snd.fst)
    W.fst.fst.snd.snd (.pi fun j ↦ (W.snd.snd.app j.1).app j.2)
    (raw_easy s e)
  simp only [records_ok] at h
  exact KV.mono (KV.sum h) A.pay

abbrev Rows (d : File p) := ∀ i, (d i).Rows

def load (d : File p) (r : Rows d) : Loads p := fun i ↦ (d i).pack (r i).val

def store (lut : LUT p) : Store p := fun k ↦ KV.answer (rom lut k)

def LocalSpec (y : Input p → ℚ) : Prop :=
  ∀ (lut : LUT p) b c d, (∀ i, Desc.Valid (d i) (cap p i)) →
    y ((b,c,store lut),d) =
      ∑ r, if Mural c (sheets b (load d r)) then ∏ i, (d i).factor lut (r i).val else 0

lemma contract (u : Bounds p) (lut : LUT p) (d : File p) (v : ∀ i, (d i).Valid (cap p i))
    (l : Loads p) :
    ∑ q : Quiz p, (∏ i, tensor (s i) (d i,l i,q i)) *
      ∏ j : QIx p, KV.sign (store lut (q j.1 j.2)) =
    ∑ r, if load d r = l then ∏ i, (d i).factor lut (r i).val else 0 := by
  simp_rw [Fintype.prod_sigma (ι := Slot p), store, fun k ↦ KV.sign_answer (dig_rom lut k),
    ← Finset.prod_mul_distrib]
  change (∑ q : Quiz p, ∏ i, tensor (s i) (d i,l i,q i) * wt lut (q i)) = _
  rw [← Fintype.prod_sum (fun i q ↦ tensor (s i) (d i,l i,q) * wt lut q)]
  simp_rw [fun i ↦ Stream.correct _ (s i) lut u (v i)]
  rw [Fintype.prod_sum]
  simp [Finset.prod_ite_zero,load,funext_iff]

lemma local_ok (u : Bounds p) : LocalSpec (localKernel s) := by
  intro lut b c d v
  rw [localKernel,Fintype.sum_prod_type]
  simp only [raw, ← Finset.ite_sum_zero]
  simp_rw [contract s u lut d v, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_eq_single (load d r)]
  · simp
  · intro _ ne; simp [Ne.symm ne]

/-! ### Exposure to worker pins -/

abbrev Cmd (p : Params) := (LitLocal p → Frame p) × Ink p × Store p × File p
abbrev LabelIx (p : Params) := p.InstrBase × p.Lanes

lemma enc_exists (A : Adequate p) :
    ∃ enc : Cmd p → LabelIx p → Bool, Wired enc ∧ Injective enc := by
  have b := ((frameBox p).fun_type (LitLocal p)).prod
    ((inkBox p).prod ((storeBox p).prod (fileBox p)))
  have he : card (LabelIx p) = p.instrRows * p.H := by
    rw [card_prod,card_fin,p.card_lanes]
  obtain ⟨f,w,i⟩ := KV.pack (b.mono A.space).thin
  let e := Fintype.equivFinOfCardEq he
  refine ⟨_,.pi (fun j ↦ ((wired_finBits _).comp w).app (e j)), ?_⟩
  intro x y h
  refine i ((finBits _).injective (funext fun j ↦ ?_))
  obtain ⟨j,rfl⟩ := e.surjective j
  exact congrFun h j

variable (enc : Cmd p → LabelIx p → Bool)

def jl (s : LitLocal p) : Terminal p := .inl (.inr (.inr s))

def cmd (a : Input p) : Cmd p :=
  (a.1.1 ∘ jl, a.1.2.1,a.1.2.2,a.2)

def expose (a : Input p) : Rail p.k p.RailSlot × p.PrivatePins :=
  (fun i d (s,h,l,o) ↦ a.1.1 (.inl (.inl ((i,d),s,h))) l o, fun
    | (.inl s,h,l,o) => a.1.1 (.inl (.inr (.inl (s,h)))) l o
    | (.inr (.inl s),lane) => enc (cmd a) (s,lane)

    | (.inr (.inr (d,u,s)),h,l,o) => a.1.1 (.inr (d,u,s,h)) l o)

lemma expose_wire (w : Wired enc) : Wired (expose enc) := by
  let I := Wired.id (α := Input p)
  have R t l o := ((I.fst.fst.app t).app l).app o
  have c : Wired (@cmd p) := .pair (.pi fun _ ↦ I.fst.fst.app _)
    (.pair I.fst.snd.fst (.pair I.fst.snd.snd I.snd))
  refine .pair (.pi fun i ↦ .pi fun d ↦ .pi ?_) (.pi ?_)
  · rintro ⟨s,h,l,o⟩; exact R _ _ _
  · rintro ⟨s|s|⟨d,u,s⟩,h,l,o⟩
    · exact R _ _ _
    · exact (w.comp c).app _
    · exact R _ _ _

lemma expose_inj (i : Injective enc) : Injective (expose enc) := by
  intro a b e
  have aux := congrFun (congrArg Prod.snd e)
  have c : cmd a = cmd b := i (funext fun j ↦ aux (.inr (.inl j.1),j.2))
  simp only [cmd,Prod.mk.injEq] at c
  obtain ⟨l,h,g,j⟩ := c
  refine Prod.ext (Prod.ext (funext ?_) (Prod.ext h g)) j
  rintro ((⟨⟨k,d⟩,s,h⟩ | ⟨s,h⟩ | x) | ⟨d,u,s,h⟩)
  · funext l o
    exact congrArg (fun z ↦ z.1 k d (s,h,l,o)) e
  · exact funext fun l ↦ funext fun o ↦ aux (.inl s,h,l,o)
  · exact congrFun l x
  · exact funext fun l ↦ funext fun o ↦ aux (.inr (.inr (d,u,s)),h,l,o)

def file (d : Layout p) (u : p.Worker) : File p := fun i ↦ d (u,i)

def ins (lut : LUT p) (z : p.Lits × Layout p × Paint p × Patch p) : p.Instr := fun lane (u,s) ↦
  enc (fun j l o ↦ z.1 (j.2,l,o) (u,j.1),
    projectHere z.2.2.1 z.2.2.2 u, store lut, file z.2.1 u) (s,lane)

lemma ins_wire (w : Wired enc) (lut : LUT p) : Wired (ins enc lut) := by
  let I := Wired.id (α := p.Lits × Layout p × Paint p × Patch p)
  refine .pi fun lane ↦ .pi ?_
  rintro ⟨u,s⟩
  have proj : Wired (fun z : p.Lits × Layout p × Paint p × Patch p ↦
      projectHere z.2.2.1 z.2.2.2 u) := by
    refine .pi ?_
    rintro (s|j)
    · exact I.snd.snd.fst.app _
    · exact I.snd.snd.snd.app _
  exact (w.comp (.pair (.pi (fun _ ↦ .pi (fun _ ↦ .pi (fun _ ↦ (I.fst.app _).app _))))
    (.pair proj (.pair (.const _) (.pi fun _ ↦ I.snd.fst.app _))))).app _

def cframe (k : p.Cables) (u v : p.Worker) (j : CableLocal p) : Frame p :=
  fun l o ↦ k (j.2,l,o) (u,v,j.1)

def truck (p : Params) : p.Cables ≃ Truck p where
  toFun k := fun (u,v,j,w) ↦ blocks p (cframe k u v j) w
  invFun g := fun (h,l,o) (u,v,s) ↦
    (blocks p).symm (fun w ↦ g (u,v,(s,h),w)) l o

  left_inv := by
    intro k
    ext ⟨h,l,o⟩ ⟨u,v,s⟩
    simp [cframe]
  right_inv := by
    intro g
    refine funext ?_
    rintro ⟨u,v,j,w⟩
    exact congrFun ((blocks p).apply_symm_apply (fun w ↦ g (u,v,j,w))) w

variable (lut : LUT p) (y : p.Assign) (l : p.Lits) (t : p.Tape) (x : p.Rails)

def bus (k : p.Cables) (u : p.Worker) : Bus p
  | .inl j =>
      let a := jackPin u j
      fun i o ↦ p.staticVal y l t x (a.2,i,o) a.1
  | .inr (false,v,j) => cframe k u v j
  | .inr (true,v,j) => cframe k v u j

lemma expose_prog (d : Layout p) (c : Paint p) (e : Patch p) (k : p.Cables) (u) :
    expose enc ((bus y l t x k u,projectHere c e u,store lut),file d u) =
    (p.railVal y x u,p.privateVal t (ins enc lut (l,d,c,e)) k u) := by
  refine Prod.ext rfl (funext ?_)
  rintro ⟨s|s|⟨_|_,v,s⟩,h,i,o⟩ <;> rfl

def localRows (d : Layout p) : Choices d ≃ (∀ u, Rows (file d u)) where
  toFun r u i := r (u,i)
  invFun s i := s i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma contents (k : p.Cables) (u) (d : Layout p) (r : Choices d) :
    sheets (bus y l t x k u) (load (file d u) (localRows d r u)) =
    projectHere (content d r (jacks y l t x)) (truck p k) u := by
  apply funext
  rintro ((_|_)|⟨_|_,v,j,w⟩) <;> rfl

lemma programmable {z : Input p → ℚ} (hz : LocalSpec z)
    (wire : Wired enc) {w : p.Kernel} (spec : ∀ a, w (expose enc a) = z a) :
    Programmable w := by
  intro lut
  refine ⟨ins enc lut, ins_wire _ wire lut, ?_⟩
  intro l d c e y t x v
  unfold Params.agg
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (truck p) _ _ fun k ↦ ?_
  simp_rw [← expose_prog, spec, fun u ↦ hz lut _ _ (file d u) (fun i ↦ v (u,i))]
  rw [Fintype.prod_sum, ← (localRows d).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.prod_ite_zero,contents,weight,Fintype.prod_prod_type,
    Finset.mem_univ,true_implies,Legal]
  rfl

theorem hardware (A : Adequate p) :
    ∃ w : p.Kernel, Tagged p.h (width p) (price p) w ∧ Programmable w := by
  obtain ⟨enc,b,i⟩ := enc_exists A
  choose s e using fun j ↦ A.slot (A.ports j)
  refine ⟨_, KV.map (tagged s e A) (expose_wire _ b), programmable enc (local_ok s A.bounds) b ?_⟩
  intro a
  simp only [(expose_inj enc i).eq_iff, Fintype.sum_ite_eq']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.HW

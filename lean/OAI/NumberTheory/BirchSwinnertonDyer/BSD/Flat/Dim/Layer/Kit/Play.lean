module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Factory

/-!
## Short tape hardware

Given a history and pins satisfying its address, play with free
state arrays. This realizes the closed kernel as a sum of digits.
Play root uses state arrays expressed in *physical* layout coordinates:
as a result, arbitrary such arrays are possible; and we can take
the root to digit and report by an oracle program (see `program`).
-/

set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
noncomputable section
open Motif
open Fintype (card)

variable (s : Kit)

/-- State array, path coordinates. -/
abbrev Internal := s.Stripe → s.State

/-- State array, physical coordinates. -/
abbrev Field := s.Grid → s.CellIx → s.Word

/-- Root data besides external pins. -/
abbrev Seed := s.First × s.Second × s.Field

theorem seed_full : Full s.Seed := by
  have w : Full s.Label := (Full.bitVec _).arr
  exact w.arr.prod (w.arr.prod Full.bool.arr.arr.arr)

theorem seed_small : Thin (s.B^50*s.R) s.Seed :=
  ((thinArr _ s.thinLabel).prod ((thinArr _ s.thinLabel).prod
    (thinArr _ (thinArr _ s.thinWord)))).mono (by lane_cost s [s.cellCount])

/-- Genuine play. -/
structure Play where
  x : s.External
  σ : s.Addr
  μ : s.First
  ν : s.Second
  z : s.Internal
  address : s.Correct x σ

abbrev Ambient := s.External × s.Hist × s.Internal

def embed (w : s.Play) : s.Ambient := (w.x,(w.σ,w.μ,w.ν),w.z)

theorem embed_injective : Function.Injective s.embed := by
  rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h
  cases h; rfl

instance : Fintype s.Play := Fintype.ofInjective s.embed s.embed_injective

theorem play_sum (u : s.External → s.Hist → s.Internal → ℚ) :
    (∑ w : s.Play, u w.x (w.σ,w.μ,w.ν) w.z) =
      ∑ x, ∑ h, ∑ z, test (s.Correct x h.1) * u x h z := by
  refine (Fintype.sum_of_injective s.embed s.embed_injective _
    (fun q ↦ test (s.Correct q.1 q.2.1.1) * u q.1 q.2.1 q.2.2) ?_ ?_).trans ?_
  · rintro ⟨x,⟨σ,μ,ν⟩,z⟩ hk
    have bad : ¬s.Correct x σ := fun h ↦ hk ⟨⟨x,σ,μ,ν,z,h⟩,rfl⟩
    simp [bad]
  · intro w; simp [embed,w.address]
  · simp only [Fintype.sum_prod_type]

namespace Layout
variable {s : Kit} (l : s.Layout)

/-- Which path? -/
def stripe (b : Bool) (i : s.Grid) := (l.coord b i).2

theorem coord_eq (b i) : l.coord b i = (i.1,l.stripe b i) :=
  Prod.ext (l.coord_phase ..) rfl

@[simp] theorem stripe_chain (b i) : l.stripe b (l.chain b i) = i.2 := by simp [stripe]

@[simp] theorem stripe_tile (i) :
    l.stripe false (l.tile i) = l.stripe true i := by simp [stripe]

@[simp] theorem stripe_join (i) :
    l.stripe true (l.join i) = l.stripe false i := by simp [stripe]

/-- Physical state slots are arranged according to their owner side. -/
def arrange : s.Internal ≃ s.Field where
  toFun z i d := z (l.stripe (s.owner d).1 i) i.1 d
  invFun x a j d := x (l.chain (s.owner d).1 (j,a)) d
  left_inv z := by funext a j d; simp [l.phase]
  right_inv x := by funext i d; simp [← l.coord_eq]

end Layout

namespace Factory

variable {s : Kit} (f : s.Factory)

/-- Layout of play. -/
def L (w : s.Play) := f.layout w.σ w.μ

def root (w : s.Play) : s.External × s.Seed :=
  (w.x,w.μ,w.ν,(f.L w).arrange w.z)

theorem root_inj : Function.Injective f.root := by
  rintro ⟨x,σ,μ,ν,z,h⟩ ⟨x',σ',μ',ν',z',h'⟩ e
  simp only [root,L,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,k⟩ := e
  have eσ : σ = σ' := Equiv.ext (congrFun (h.symm.trans h'))
  subst σ'
  cases (f.layout σ μ).arrange.injective k
  rfl

theorem root_image (t) :
    t ∈ Set.range f.root ↔ Function.Bijective t.1.1.addr := by
  constructor
  · rintro ⟨w,rfl⟩
    change Function.Bijective w.x.1.addr
    rw [w.address]; exact w.σ.bijective
  · rcases t with ⟨x,μ,ν,y⟩
    change Function.Bijective x.1.addr → _
    intro h
    let σ : s.Addr := Equiv.ofBijective _ h
    obtain ⟨z,rfl⟩ := (f.layout σ μ).arrange.surjective y
    exact ⟨⟨x,σ,μ,ν,z,rfl⟩,rfl⟩

def note (w : s.Play) := f.report w.σ w.μ w.ν
def count (w : s.Play) := f.bill w.σ w.μ w.ν

/-- Evaluation at state array. -/
def run (σ μ) (ν : s.Second) (x) (z : s.Internal) :=
  ∏ a, f.m.run (f.color σ μ a) (f.row σ μ a) (ν a) (f.boundary σ μ x a) (z a)

def digit (w : s.Play) := f.run w.σ w.μ w.ν w.x w.z

theorem digit_ok (w) : Dig (f.digit w) := by
  unfold digit run
  exact Dig.prod fun _ ↦ f.m.runDig ..

theorem kernel_run (σ μ ν x) : f.kernel σ μ ν x = ∑ z, f.run σ μ ν x z :=
  Fintype.prod_sum _

theorem closed_sum (r x) :
    f.closed r x = ∑ w, if f.note w = r ∧ (f.root w).1 = x then f.digit w else 0 := by
  refine Eq.trans ?_ (s.play_sum (fun y h z ↦
    if f.report h.1 h.2.1 h.2.2 = r ∧ y = x then
      f.run h.1 h.2.1 h.2.2 y z else 0)).symm
  rw [Fintype.sum_eq_single x (by intro y hy; simp [hy])]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases e : f.report h.1 h.2.1 h.2.2 = r <;>
    simp [e,term,kernel_run,Finset.mul_sum]

/-! Layout and metadata -/

variable {Γ : Info s.Play}

/-- Layout output signals. -/
def metaOut (w : s.Play) :=
  (f.L w).infoOut (s.rawEnd w.x) w.μ w.ν

theorem layout_query (r : Pay Γ 0 f.root) :
    Ask s.g s.v Γ (s.n^80*s.R) 2 (fun _ ↦ 2) f.metaOut := by
  apply Ask.start
  have hμ : Pay Γ 0 Play.μ := r.snd.fst
  buy ks := Pay.pi fun i ↦ f.m.pay_key (hμ.app i)
  have addr : Pay Γ 0 (fun w i ↦ w.σ i) :=
    r.fst.fst.fst.congr fun w ↦ w.address
  have raw : Pay Γ 0 (fun w ↦ s.rawEnd w.x) := by
    refine .all fun b ↦ .all fun i ↦ .both ?_ (.all fun t ↦ .all fun j ↦ .all fun d ↦
      .all fun k ↦ ((r.fst.snd.app j).app d).app (b,i,t,k))
    cases b
    · exact r.fst.fst.snd.fst.app i
    · exact r.fst.fst.snd.snd.app i
  have hν : Pay Γ 0 Play.ν := r.snd.snd.fst
  query out := f.planner.learn s.endpointThin Play.σ addr ks raw hμ hν
  exact .finish out ⟨by lane_cost s, by simp, by simp⟩

/-- Select path at physical endpoint. -/
def path (b : Bool) (i : s.Grid) (w : s.Play) := (f.L w).stripe b i

def hue (b i) (w : s.Play) := f.color w.σ w.μ (f.path b i w)
def labels (b i) (w : s.Play) := f.row w.σ w.μ (f.path b i w)
def label (b i) (w : s.Play) := w.ν (f.path b i w)
def pins (b i) (w : s.Play) := f.boundary w.σ w.μ w.x (f.path b i w)
def state (b i) (w : s.Play) := w.z (f.path b i w)

theorem hue_pay (h : Pay Γ 0 f.metaOut) (b i) : Pay Γ 0 (f.hue b i) :=
  ((h.snd.snd.snd.snd.app b).app i).fst

theorem label_pay (h : Pay Γ 0 f.metaOut) (b i) : Pay Γ 0 (f.label b i) :=
  ((h.snd.snd.snd.snd.app b).app i).snd

theorem first_pay (h : Pay Γ 0 f.metaOut) (b i) :
    Pay Γ 0 (fun w ↦ f.labels b i w i.1) := by
  refine ((h.snd.snd.snd.fst.app b).app i).congr fun w ↦ ?_
  change (f.L w).first w.μ b i = _
  rw [Layout.first,(f.L w).coord_eq]; rfl

theorem pins_pay (h : Pay Γ 0 f.metaOut) (b i) :
    Pay Γ 0 (fun w ↦ f.pins b i w i.1 b) := by
  refine ((h.snd.snd.fst.app b).app i).congr fun w ↦ ?_
  change _ = s.rawEnd w.x b ((f.L w).entry b (i.1,(f.L w).stripe b i))
  simp only [← Layout.coord_eq, Layout.entry, Equiv.trans_apply, Layout.chain_coord]
  rfl

theorem state_pay (r : Pay Γ 0 f.root) (b i) (d) (hd : (s.owner d).1 = b) :
    Pay Γ 0 (fun w ↦ f.state b i w i.1 d) := by
  subst b
  exact (r.snd.snd.snd.app i).app d

theorem note_pay (r : Pay Γ 0 f.root) (h : Pay Γ 0 f.metaOut) :
    Pay Γ (s.n^80*s.R) (fun w ↦ (f.note w).2) := by
  have low₁ : (s.R₁^3+1)*s.V < 2^s.high := by kit_bounds s
  have low₂ : (s.R₂^3+1)*s.V < 2^s.high := by kit_bounds s
  have early (w : s.Play) (i) : f.early w.μ i < 2^s.high :=
    (f.early_le _ _).trans_lt low₁
  have late' (w : s.Play) (i) : f.lateStamp w.σ w.μ w.ν i < 2^s.high :=
    (f.lateStamp_le ..).trans_lt low₂
  have hμ : Pay Γ 0 Play.μ := r.snd.fst
  have hν : Pay Γ 0 Play.ν := r.snd.snd.fst
  have hue : Pay Γ 0 (fun w ↦ f.color w.σ w.μ) := h.snd.fst
  have a := (Pay.pi fun i ↦ (f.m.compute₁ (hμ.app i)).stamp).sumStamp s.high
    (fun w j ↦ by rw [← Finset.sum_apply]; exact early w j)
  have b := (Pay.pi fun i ↦ (f.m.compute₂ (hue.app i) (hν.app i)).stamp).sumStamp s.high
    (fun w j ↦ by rw [← Finset.sum_apply]; exact late' w j)
  exact Pay.ofStamp (((a.zip b s.high early late').congr
    (fun w ↦ (f.report_stamp w.σ w.μ w.ν).symm)).mono (by lane_cost s))

/-! Tile exchange -/

def tileData (b) (w : s.Play) (i) :=
  s.tileSend (f.state b i w) i.1

def tileMask (b) (w : s.Play) (i) :=
  f.m.tileMask (f.hue b i w) (f.labels b i w i.1) (f.label b i w) i.1

def tileRecv (w : s.Play) (i) :=
  restrict (f.tileMask true w i) (f.tileData true w i)

theorem tileData_tile (w i) :
    f.tileData false w ((f.L w).tile i) = f.tileData true w i := by
  simp [tileData,state,path]

theorem tileMask_tile (w i) :
    f.tileMask false w ((f.L w).tile i) = f.tileMask true w i := by
  simp [tileMask,hue,labels,label,path]

def billTile (w : s.Play) := s.exchangeBill (f.tiles w.σ w.μ w.ν)

theorem tile_bill (w) :
    s.exchangeBill (f.tileMask false w) = f.billTile w := by
  rw [billTile, ← s.exchangeBill_reindex ((f.L w).coord false) (f.tiles w.σ w.μ w.ν)]
  congr 1
  funext i
  rw [Layout.coord_eq]; rfl

variable (hw : f.m.Hardware)

theorem tileData_pay (r : Pay Γ 0 f.root) :
    Pay Γ 0 (f.tileData false) :=
  Pay.all fun i ↦ .all fun d ↦
    (f.state_pay r false i _ (by rw [s.owner_along])).app d.2.2

include hw in
theorem tileMask_pay (h : Pay Γ 0 f.metaOut) (b) :
    Pay Γ (card s.Grid*(2*s.work)) (f.tileMask b) :=
  Pay.pi fun i ↦ hw.tile i.1 (f.hue_pay h b i) (f.first_pay h b i) (f.label_pay h b i)

include hw in
theorem tile_query (r : Pay Γ 0 f.root) (h : Pay Γ 0 f.metaOut) :
    Ask s.g s.v Γ (s.n^80*s.R) (1+s.lanes) f.billTile f.tileRecv := by
  apply Ask.start
  buy send := f.tileMask_pay hw h false
  buy recv := f.tileMask_pay hw h true
  query got := s.exchange s.raw (fun w ↦ (f.L w).tile) h.fst.fst s.tileCap send
    (recv.congr (fun w ↦ funext fun i ↦ (f.tileMask_tile w i).symm)) (f.tileData_pay r)
  refine .finish (got.congr ?_) ⟨?_, by simp, by simp [tile_bill]⟩
  · intro w; funext i; rw [tileMask_tile,tileData_tile]; rfl
  · lane_cost s

/-! Join exchange -/

/-- Transfer from right to left at *next* phase: sent phase here. -/
def joinPhase (s : Kit) (b : Bool) (i : s.Grid) :=
  if b then i.1 else i.1-1

def joinData (b) (w : s.Play) (i) :=
  s.joinSend (f.state b i w) (joinPhase s b i)

def joinMask (b) (w : s.Play) (i) :=
  f.m.joinMask (f.hue b i w) (f.label b i w) (joinPhase s b i)

def probeMask (b) (w : s.Play) (i) :=
  if joinPhase s b i = s.last then f.joinMask b w i else fun _ ↦ false

def joinRecv (w : s.Play) (i) :=
  restrict (f.joinMask false w i) (f.joinData false w i)

theorem joinData_join (w i) :
    f.joinData true w ((f.L w).join i) = f.joinData false w i := by
  simp [joinData,state,path,joinPhase]

theorem joinMask_join (w i) :
    f.joinMask true w ((f.L w).join i) = f.joinMask false w i := by
  simp [joinMask,hue,label,path,joinPhase]

theorem probeMask_join (w i) :
    f.probeMask true w ((f.L w).join i) = f.probeMask false w i := by
  simp [probeMask,joinMask_join,joinPhase]

def billProbe (w : s.Play) := s.exchangeBill (f.probes w.σ w.μ w.ν)

theorem probe_bill (w) :
    s.exchangeBill (f.probeMask true w) = f.billProbe w := by
  rw [billProbe, ← s.exchangeBill_reindex ((f.L w).coord true) (f.probes w.σ w.μ w.ν)]
  congr 1
  funext i
  rw [Layout.coord_eq]; rfl

theorem joinData_pay (r : Pay Γ 0 f.root) :
    Pay Γ 0 (f.joinData true) :=
  Pay.all fun i ↦ .all fun d ↦
    (f.state_pay r true i (s.next d.1) rfl).app d.2

include hw in
theorem joinMask_pay (h : Pay Γ 0 f.metaOut) (b) :
    Pay Γ (card s.Grid*s.work) (f.joinMask b) :=
  Pay.pi fun i ↦ hw.join (joinPhase s b i) (f.hue_pay h b i) (f.label_pay h b i)

theorem probe_pay {b} (m : Pay Γ 0 (f.joinMask b)) : Pay Γ 0 (f.probeMask b) := by
  refine .all fun i ↦ ?_
  unfold probeMask
  split
  · exact m.app i
  · exact .const _

include hw in
theorem join_query (r : Pay Γ 0 f.root) (h : Pay Γ 0 f.metaOut) :
    Ask s.g s.v Γ (s.n^80*s.R) (1+s.lanes) f.billProbe f.joinRecv := by
  apply Ask.start
  buy send := f.joinMask_pay hw h true
  buy recv := f.joinMask_pay hw h false
  have msg := f.joinData_pay r
  query got := s.exchange s.raw (fun w ↦ (f.L w).join) h.fst.snd s.joinCap (f.probe_pay send)
    ((f.probe_pay recv).congr (fun w ↦ funext fun i ↦ (f.probeMask_join w i).symm)) msg
  buy static := Pay.pi fun i ↦ (send.app i).restrict (msg.app i)
  refine .finish (.all fun i ↦ ?_) ⟨?_, by simp, by simp [probe_bill]⟩
  · by_cases hi : i.1 = 0
    · have phase : joinPhase s false i = s.last := by simp [joinPhase,hi,last]
      refine (got.app i).congr fun w ↦ ?_
      rw [probeMask_join,joinData_join,probeMask,_root_.ite_eq_left phase]; rfl
    · refine (static.app (i.1-1,i.2)).congr fun w ↦ ?_
      rw [← (f.L w).join_nonzero hi,joinMask_join,joinData_join]; rfl
  · lane_cost s [s.joinCap]

/-! Product of gate digits -/

def gate (w : s.Play) (i) (p : Party₁ s.k) :=
  f.m.node (f.hue p.1 i w) (f.labels p.1 i w) (f.label p.1 i w)
    (f.pins p.1 i w) (f.state p.1 i w) i.1 p

theorem gate_chain (w j a) (p : Party₁ s.k) :
    f.gate w ((f.L w).chain p.1 (j,a)) p =
      f.m.node (f.color w.σ w.μ a) (f.row w.σ w.μ a) (w.ν a)
        (f.boundary w.σ w.μ w.x a) (w.z a) j p := by
  simp [gate,hue,labels,label,pins,state,path,Layout.phase]

theorem gates (w) :
    ∏ p, ∏ i, f.gate w i p = f.digit w := by
  calc
    _ = ∏ p, ∏ i, f.gate w ((f.L w).chain p.1 i) p :=
      Finset.prod_congr rfl fun p _ ↦
        (Equiv.prod_comp ((f.L w).chain p.1) (fun i ↦ f.gate w i p)).symm
    _ = _ := by
      rw [Finset.prod_comm,Fintype.prod_prod_type_right]
      simp only [gate_chain]
      rfl

include hw

theorem gate_pay (r : Pay Γ 0 f.root) (h : Pay Γ 0 f.metaOut)
    (tile : Pay Γ 0 f.tileRecv) (join : Pay Γ 0 f.joinRecv)
    (i p) :
    Pay Γ (s.n^80*s.p) (fun w ↦ signBits (f.gate w i p)) := by
  rcases p with ⟨b,t⟩
  refine hw.digit i.1 b t
    (μ:=f.labels b i) (x:=f.pins b i) (z:=f.state b i)
    (f.hue_pay h b i) (f.first_pay h b i) (f.label_pay h b i) (f.pins_pay h b i)
    (f.state_pay r b i) ?_ ?_
  · rintro rfl; exact tile.app i
  · rintro rfl; exact join.app i

theorem digit_pay (r : Pay Γ 0 f.root) (h : Pay Γ 0 f.metaOut)
    (tile : Pay Γ 0 f.tileRecv) (join : Pay Γ 0 f.joinRecv) :
    Pay Γ (s.n^100*s.R) (fun w ↦ signBits (f.digit w)) := by
  have signs := (Pay.pi fun p ↦
    (Pay.pi fun i ↦ f.gate_pay hw r h tile join i p).prodSign).prodSign
  exact (signs.congr (fun w ↦ congrArg signBits (f.gates w))).mono (by lane_cost s)

/-- Full program. -/
theorem program :
    Ask s.g s.v (.at f.root) (s.n^700*s.R) (s.B^40) f.count
      (fun w ↦ (signBits (f.digit w), (f.note w).2)) := by
  apply Ask.start
  have r := Pay.input f.root
  query info := f.layout_query r
  query tile := f.tile_query hw r info
  query join := f.join_query hw r info
  refine .finish ((f.digit_pay hw r info tile join).pair (f.note_pay r info))
    ⟨by kit_bounds s, by kit_bounds s (unfold := [lanes]), ?_⟩
  intro w
  rw [add_zero, ← add_assoc]; rfl

public theorem make (low : f.Lower) : Nonempty (Short s.toBase) :=
  realize s.catCount s.seed_full s.seed_small f.root f.root_inj f.root_image
    f.note f.digit f.digit_ok f.closed f.closed_sum low.price low.accurate
    f.count (fun _ ↦ rfl) (f.program hw)

end Factory
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Coords.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom.Loom


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom
open Wide
open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open Category Limits Preadditive

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type} {P : Pack C}

structure Setup (V : Type) (P : Pack C) where
  X : Wide V C
  c : X.Coords
  F : X.Frame
  s : Finset V
  a : Pole V
  hs : s.Nonempty

namespace Setup
variable (d : Setup V P) {n : ℤ}

abbrev L := d.X.LA d.s
abbrev r := radius d.X d.s d.a
abbrev b (n : ℤ) := fill d.s d.a (n : ℝ)

lemma high : d.X.High (d.b d.r) := radius_high _ _ d.hs
lemma low : d.X.Low (d.b (-d.r)) := by
  rw [b,Int.cast_neg]; exact radius_low _ _ d.hs

lemma covers (m n : ℤ) : Covers d.s (d.b m) (d.b n) := (fill_covers ..).trans (covers_fill ..)
lemma mono : Monotone d.b := fun _ _ h => fill_mono _ _ (Int.cast_le.mpr h)

lemma bp (n : ℤ) (v : d.s) : -d.b n v = ((-n:ℤ):ℝ) := by simp [b]
lemma bm (v : d.s) : -d.b (-d.r) v = (d.r:ℝ) := by simp [b]

include d in
lemma ne : Nonempty V := let ⟨v,_⟩ := d.hs; ⟨v⟩

abbrev E (n : ℤ) := core (d.X.E (d.b n))
abbrev A := d.X.E (d.b d.r)
abbrev M := d.X.mixParts P d.s (d.b (-d.r)) (d.b d.r)
abbrev Parts (n : ℤ) := core (d.X.mixParts P d.s (d.b d.r) (d.b n))

def detect : SplitMono (d.X.readAll P d.s (d.b (-d.r)) d.high) :=
  letI := d.ne
  d.F.detectAll P d.s d.low d.high (d.covers ..)

def hub : Hub d.L d.r d.A where
  bound := radius_pos ..
  M := d.M
  put := d.c.inParts P d.s _ _ _ _ (d.bp _) d.bm
  get := d.c.outParts P d.s _ _ _ _ (d.bp _) d.bm
  put_get := d.c.inParts_outParts ..
  get_put := d.c.outParts_inParts ..
  i := d.X.readAll P d.s _ d.high
  q := d.detect.retraction
  iq := d.detect.id

abbrev layout := shellLayout d.X d.s d.a d.hs (d.hub.Y P)

def put (n : ℤ) : d.Parts n ⟶ d.L :=
  d.c.inParts P d.s _ _ _ _ (d.bp _) (d.bp _)

def get (n : ℤ) : d.L ⟶ d.Parts n :=
  d.c.outParts P d.s _ _ _ _ (d.bp _) (d.bp _)

@[reassoc] lemma put_get (n : ℤ) : d.put n ≫ d.get n = 𝟙 _ := d.c.inParts_outParts ..
@[reassoc] lemma get_put (n : ℤ) :
    d.get n ≫ d.put n = d.L.mask (d.L.mid (-n) (-d.r)) :=
  d.c.outParts_inParts ..


variable (hn : d.r ≤ n)

def expn (hn : d.r ≤ n) : d.E n ⟶ d.L := d.c.expandAll d.s (d.high.mono (d.mono hn))

lemma expn_allows : (d.expn hn).Allows 0 (-n) :=
  d.c.expandAll_allows d.s _ fun v hv => (d.bp n ⟨v,hv⟩).ge

@[reassoc] lemma expn_get :
    d.expn hn ≫ d.get n = coreMap (d.X.readAll P d.s _ (d.high.mono (d.mono hn))) :=
  d.c.expandAll_outParts ..

@[reassoc] lemma expn_inc {m : ℤ} (hm : d.r ≤ m) (h : m ≤ n) :
    coreMap (d.X.inc (d.high.mono (d.mono hm)) (d.mono h)) ≫ d.expn hn =
      d.expn hm := d.c.inc_expandAll ..

@[reassoc] lemma expn_center : d.expn le_rfl ≫ d.hub.center = 𝟙 _ := by
  have e : d.expn le_rfl ≫ d.hub.get = coreMap d.hub.i :=
    d.c.expandAll_outParts P d.s _ _ _ _ (d.bp _) d.bm d.high
  rw [Hub.center,←assoc,e,coreMap_comp,d.hub.iq,coreMap_id]

def up (hn : d.r ≤ n) : d.E d.r ⟶ d.E n := coreMap (d.X.inc d.high (d.mono hn))

@[reassoc] lemma up_expn : d.up hn ≫ d.expn hn = d.expn le_rfl := d.expn_inc hn le_rfl hn

/-- Lift principal parts; subtract the middle summand. -/
def raise (hn : d.r ≤ n) : d.Parts n ⟶ d.E n :=
  coreMap (d.F.columns P d.s d.high (d.mono hn)) ≫
    (𝟙 _ - d.expn hn ≫ d.hub.center ≫ d.up hn)

@[reassoc] lemma up_get : d.up hn ≫ d.expn hn ≫ d.get n = 0 := by
  rw [up,expn_get,coreMap_comp,d.X.inc_readAll,coreMap_zero]

@[reassoc] lemma raise_get : d.raise hn ≫ d.expn hn ≫ d.get n = 𝟙 _ := by
  rw [raise,assoc,sub_comp,assoc,assoc,d.up_get,comp_zero,comp_zero,
      sub_zero,id_comp,expn_get,coreMap_comp,Frame.columns_readAll,coreMap_id]

@[reassoc] lemma raise_center : d.raise hn ≫ d.expn hn ≫ d.hub.center = 0 := by
  rw [raise,assoc,sub_comp,assoc,assoc,d.up_expn_assoc,d.expn_center,
      comp_id,id_comp,sub_self,comp_zero]

abbrev Head := d.L.lt (-d.r)
abbrev Γ := slot d.L d.Head d.A

@[reassoc] lemma expn_head :
    d.expn hn ≫ d.L.mask d.Head = d.expn hn ≫ d.get n ≫ d.put n := by
  nth_rw 1 [← (col_allows_iff _).mp (d.expn_allows hn)]
  rw [assoc,mask_comp,d.get_put]

/-- Chosen section for each coordinate. -/
def col : ∀ x : d.Γ.ι, core (d.Γ.obj x) ⟶ d.E (d.layout.width x)
  | none => 𝟙 _
  | some x =>
    d.L.ιCore x.1 ≫ d.get _ ≫ d.raise (d.layout.width_ge (some x))

lemma col_none : d.col none = 𝟙 _ := by rw [col]

lemma col_head (x) :
    d.col (some x) ≫ d.expn (d.layout.width_ge (some x)) ≫ d.L.mask d.Head =
      d.L.ιCore x.1 := by
  rw [expn_head,col,assoc,assoc,raise_get_assoc,d.get_put,ιCore_mask]
  exact ⟨show -(-d.L.d x.1) ≤ d.L.d x.1 by omega,x.2⟩

lemma col_ret (x) :
    d.col x ≫ d.expn (d.layout.width_ge x) ≫ d.hub.ret = d.Γ.ιCore x := by
  apply πCore_ext
  rintro (_|y)
  · rw [assoc,assoc,d.hub.ret_none]
    cases x with
    | none =>
      rw [d.col_none,id_comp,ιCore_πCore]
      exact d.expn_center
    | some x =>
      rw [col,assoc,assoc,raise_center,comp_zero,comp_zero,ιCore_πCore_ne]
      simp
  rw [assoc,assoc,d.hub.ret_some]
  cases x with
  | none =>
    rw [d.col_none,id_comp,ιCore_πCore_ne (by simp)]
    exact col_comp_πCore _ _ |>.trans (by rw [(d.expn_allows _).eq_zero le_rfl y.2,coreMap_zero])
  | some x =>
    rw [←mask_πCore _ d.Head y.2,←assoc _ (d.L.mask _),←assoc,d.col_head]
    by_cases e : x = y
    · subst y; rw [ιCore_πCore,ιCore_πCore]
    · rw [ιCore_πCore_ne (fun h => e (Subtype.ext h)),ιCore_πCore_ne (by simpa)]

def enter : d.Γ ⟶ d.L :=
  fromCols (fun x => d.col x ≫ d.expn (d.layout.width_ge x))
    (fun _ => ⟨1,fun x h => False.elim ((not_le.mpr (show (0:ℤ) < 1 by decide))
      (h.trans (d.layout.Γ_nonpos x)))⟩)

@[reassoc] lemma ι_enter (x) :
    d.Γ.ιCore x ≫ d.enter = d.col x ≫ d.expn (d.layout.width_ge x) :=
  by rw [enter,ιCore_fromCols]

lemma enter_ret : d.enter ≫ d.hub.ret = 𝟙 _ := by
  apply ιCore_ext
  intro x
  rw [ι_enter_assoc,col_ret,comp_id]

abbrev leave := d.hub.projection P d.enter

abbrev splitting : Splitting d.enter d.leave := d.hub.splitting P _ d.enter_ret

lemma col_kill (x) :
    d.col x ≫ d.expn (d.layout.width_ge x) ≫ d.leave = 0 := by
  rw [←assoc,←d.ι_enter,assoc,d.splitting.zero,comp_zero]

lemma base_kill : d.expn le_rfl ≫ d.leave = 0 := by
  have h := d.col_kill none
  rw [d.col_none,id_comp] at h
  exact h

lemma head_get : d.L.mask d.Head ≫ d.get n = d.get n := by
  have : Mono (d.put n) := ⟨fun f g e => by simpa [put_get] using e =≫ d.get n⟩
  rw [←cancel_mono (d.put n),assoc,d.get_put,mask_comp]
  congr 1
  exact funext fun _ => propext ⟨And.right,fun h => ⟨h.2,h⟩⟩

lemma ι_get_zero {x} (h : ¬ d.L.mid (-n) (-d.r) x) :
    d.L.ιCore x ≫ d.get n = 0 := by
  rw [←comp_id (d.get _),←d.put_get,d.get_put_assoc,ιCore_mask_zero_assoc _ _ h,zero_comp]

lemma factor {Z : DSeq C} (f : d.E n ⟶ Z) (e : d.up hn ≫ f = 0) :
    ∃ g, d.expn hn ≫ d.get n ≫ g = f := by
  have := d.ne
  let s := d.F.bumpAll P d.s d.high (d.mono hn) (d.covers ..)
  have t := congrArg coreMap s.total
  rw [coreMap_add,←coreMap_comp,←coreMap_comp,coreMap_id] at t
  replace t := t =≫ f
  unfold up at e
  rw [add_comp,id_comp,assoc,e,comp_zero,zero_add,assoc] at t
  refine ⟨coreMap s.s ≫ f, ?_⟩
  rw [d.expn_get_assoc]
  exact t

lemma expn_kill : d.expn hn ≫ d.leave = 0 := by
  obtain ⟨g,e⟩ := d.factor hn (d.expn hn ≫ d.leave) (by rw [up_expn_assoc,d.base_kill])
  suffices z : d.get n ≫ g = 0 by rw [←e,z,comp_zero]
  apply ιCore_ext
  intro x
  rw [comp_zero]
  by_cases h : d.L.mid (-n) (-d.r) x
  · let y : (d.L.restr d.Head).ι := ⟨x,h.2⟩
    have hm := d.layout.width_ge (some y)
    have le : d.layout.width (some y) ≤ n := neg_le.mp h.1
    have a := coreMap (d.X.inc (d.high.mono (d.mono hm)) (d.mono le)) ≫= e
    rw [d.expn_inc_assoc hn hm le,d.expn_inc_assoc hn hm le] at a
    change d.L.ιCore y.1 ≫ d.get n ≫ g = 0
    rw [←d.col_head y, assoc, assoc, ←assoc (d.L.mask _), d.head_get, a, d.col_kill]
  · rw [←assoc,d.ι_get_zero h,zero_comp]

lemma expand_kill {b : Pole V} (hb : d.X.High b) (h : Covers d.s d.a b) :
    d.c.expandAll d.s hb ≫ d.leave = 0 := by
  obtain ⟨n, hn, g⟩ := h.exists_fill d.r
  have e := d.expn_kill hn
  unfold expn at e
  rw [← d.c.inc_expandAll d.s hb g, assoc, e, comp_zero]

def shell : Model.Shell d.c d.s d.a d.hs where
  coreY := d.hub.Y P
  content := {
    incl := d.enter
    proj := d.leave
    ret := d.hub.ret
    sec := d.hub.sec P
    incl_proj := d.splitting.zero
    incl_ret := d.splitting.i_r
    sec_proj := d.splitting.s_p
    total := d.splitting.total
    ret_row := fun x => by
      change d.hub.ret ≫ d.Γ.πCore (some x) = _ ≫ coreMap (𝟙 _)
      rw [d.hub.ret_some,coreMap_id,comp_id]
    sec_col := fun x => by
      change _ = coreMap (𝟙 _) ≫ d.L.ιCore x.1
      rw [coreMap_id,id_comp]
      exact d.hub.sec_some ..
    expand_proj := d.expand_kill
    gen := fun x => d.col x () ()
    gen_expand := fun x => by
      rw [coreMap_of_hom]
      exact (d.ι_enter x).symm
  }
  gen_none := by
    change d.col none () () = _
    rw [d.col_none]
    simp

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom

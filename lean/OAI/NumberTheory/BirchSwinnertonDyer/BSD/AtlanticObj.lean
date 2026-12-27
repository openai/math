module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coordinates

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}



namespace BSD.Depth.DSeq
variable {T : TameSys C} [T.Law] {X : DSeq C} {B : C}

omit [RankCat C] in
lemma col_drop [RankCat C] {X : DSeq C} {B : C} (f : core B ⟶ X) : ∃ d, f.Drop d := by
  obtain ⟨k,g⟩ := f.literal.fwd 0
  exact ⟨-(k : ℝ),fun _ _ e => by simpa using g e le_rfl⟩

omit [RankCat C] in
lemma row_drop [RankCat C] {X : DSeq C} {B : C} (f : X ⟶ core B) : ∃ d, f.Drop d := by
  obtain ⟨k,g⟩ := f.literal.bwd 1
  refine ⟨k,fun _ x e => ?_⟩
  have : X.d x < k := lt_of_not_ge fun hx => (not_le_of_gt Int.one_pos) (g e hx)
  simpa using this.le

lemma Tame.isRMap_col {f : core B ⟶ X}
    (h : Tame T (fun _ : Unit => 0) (fun _ => f)) : IsRMap T .L f.mat :=
  h.isRMap () (col_drop f).choose_spec

lemma Tame.isRMap_row {f : X ⟶ core B}
    (h : Tame T (fun _ : Unit => 0) (fun _ => f)) : IsRMap T .L f.mat :=
  h.isRMap () (row_drop f).choose_spec

end BSD.Depth.DSeq

namespace BSD.P4
open Wide Laurent

/-- A wide object with tame frame. `o` is the distinguished open place
at which morphisms may be rank-theoretic rather than literal. `P` is
the packing used in determining coordinates for quotient heads. -/
structure Atlantic (o : V) (h : V → ℝ) (T : TameSys C) (P : Pack C) where
  wide : Wide V C
  frame : wide.Frame
  tame : Wide.Frame.Tame T h (fun _ : Unit => 0) (fun _ => frame)

namespace Atlantic

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    (A : Atlantic o h T P)

abbrev coords := A.frame.coords
abbrev band := A.wide.band

omit [T.RankComplete] [T.Packs P] in
lemma tame_coords [T.RankComplete] {P : Pack C} [T.Packs P] (A : Atlantic o h T P) :
    Wide.Coords.Tame T h (fun _ : Unit => 0) (fun _ => A.coords) :=
  A.tame.coords

abbrev LA (v : V) : RCat T .L :=
  .of (A.band v).LA (A.tame_coords.band (v:=fun _ => v) (.const ..)).LA

abbrev locals (s : Finset V) : RCat T .L :=
  RCat.sigma fun v : s => A.LA v

variable (s : Finset V) (a : Pole V) (hs : o ∈ s)

abbrev model (hs : o ∈ s) : Model A.coords s a :=
  A.frame.model P s a ⟨o,hs⟩

omit [T.RankComplete] [T.Packs P] in
lemma tame_model [T.RankComplete] {P : Pack C} [T.Packs P] (A : Atlantic o h T P)
    (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    Model.Tame T h (fun _ : Unit => 0) (fun _ => A.model s a hs) :=
  A.tame.model P (.const ..) (.const ..) _

abbrev Γ (hs : o ∈ s) : RCat T .L :=
  .of _ (A.tame_model s a hs).Γ

abbrev Y (hs : o ∈ s) : RCat T .L :=
  .of _ (A.tame_model s a hs).Y

def incl : A.Γ s a hs ⟶ A.locals s :=
  ((A.tame_model s a hs).incl.isRMap () (A.model s a hs).incl_drop).toHom

lemma incl_mat : (A.incl s a hs).mat = (A.model s a hs).incl.mat := rfl

def ret : A.locals s ⟶ A.Γ s a hs :=
  ((A.tame_model s a hs).ret.isRMap () (A.model s a hs).ret_drop).toHom

lemma ret_mat : (A.ret s a hs).mat = (A.model s a hs).ret.mat := rfl

def proj : A.locals s ⟶ A.Y s a hs :=
  ((A.tame_model s a hs).proj.isRMap () (A.model s a hs).proj_drop).toHom

lemma proj_mat : (A.proj s a hs).mat = (A.model s a hs).proj.mat := rfl

def sec : A.Y s a hs ⟶ A.locals s :=
  ((A.tame_model s a hs).sec.isRMap () (A.model s a hs).sec_drop).toHom

lemma sec_mat : (A.sec s a hs).mat = (A.model s a hs).sec.mat := rfl


@[reassoc (attr := simp)] lemma incl_ret :
    A.incl s a hs ≫ A.ret s a hs = 𝟙 _ :=
  byLiteral (A.model s a hs).incl_ret

@[reassoc (attr := simp)] lemma incl_proj :
    A.incl s a hs ≫ A.proj s a hs = 0 :=
  byLiteral (A.model s a hs).incl_proj

@[reassoc (attr := simp)] lemma sec_proj :
    A.sec s a hs ≫ A.proj s a hs = 𝟙 _ :=
  byLiteral (A.model s a hs).sec_proj

@[reassoc (attr := simp)] lemma sec_ret :
    A.sec s a hs ≫ A.ret s a hs = 0 :=
  byLiteral (A.model s a hs).sec_ret

lemma total :
    A.ret s a hs ≫ A.incl s a hs + A.proj s a hs ≫ A.sec s a hs = 𝟙 _ :=
  byLiteral (A.model s a hs).total

abbrev splitting : Splitting (A.incl s a hs) (A.proj s a hs) :=
  ⟨_,_,A.incl_proj ..,A.incl_ret ..,A.sec_proj ..,A.total ..⟩

instance : Mono (A.incl s a hs) := (A.splitting s a hs).ses.mono

instance : Epi (A.proj s a hs) := (A.splitting s a hs).ses.epi

lemma exp_rmap (v : V) :
    IsRMap T .L ((A.model s a hs).exp v).mat := by
  have g := ((A.tame_model s a hs).exp (v:=fun _ => v) (.const ..))
  by_cases e : v ∈ s
  · exact g.isRMap () ((A.model s a hs).exp_drop_mem e)
  · exact g.isRMap () ((A.model s a hs).exp_drop_notMem e)

def exp (v : V) : A.Γ s a hs ⟶ A.LA v :=
  (A.exp_rmap s a hs v).toHom

lemma exp_mat (v) : (A.exp s a hs v).mat = ((A.model s a hs).exp v).mat := rfl

@[reassoc (attr := simp)] lemma incl_σπ (v : s) :
    A.incl s a hs ≫ RCat.σπ _ v = A.exp s a hs v :=
  byLiteral ((A.model s a hs).incl_σπ v)


variable [T.AllObj] [T.AllMap] {v : V} {b : Pole V} {k : ℝ}

def expand (v : V) (hb : A.wide.High b) :
    (RCat.core T .L).obj (A.wide.E b) ⟶ A.LA v :=
  (A.tame_coords.expand (v:=fun _ => v) (.const ..) (.const ..) (fun _ => hb)).isRMap_col.toHom

def expandAll (hb : A.wide.High b) :
    (RCat.core T .L).obj (A.wide.E b) ⟶ A.locals s :=
  RCat.σlift fun v => A.expand v hb

def embed (hb : A.wide.High b) (_g : Covers s a b) :
    (RCat.core T .L).obj (A.wide.E b) ⟶ A.Γ s a hs :=
  A.expandAll s hb ≫ A.ret s a hs

def read (hv : v ∉ s) (l : ℝ) (hk : k ≤ -a v) :
    A.Γ s a hs ⟶ (RCat.core T .L).obj ((A.band v).B k l) :=
  ((A.tame_model s a hs).read (v:=fun _ => v) (.const ..) (.const ..)
    (Moderate.const _ l) (fun _ => hv) (fun _ => hk)).isRMap_row.toHom

lemma expand_mat (v) (hb : A.wide.High b) :
    (A.expand v hb).mat = (A.coords.expand v hb).mat := rfl

lemma expandAll_mat (hb : A.wide.High b) :
    (A.expandAll s hb).mat = (A.coords.expandAll s hb).mat := rfl

lemma embed_mat (hb : A.wide.High b) (g : Covers s a b) :
    (A.embed s a hs hb g).mat = ((A.model s a hs).embed hb g).mat := rfl

lemma read_mat (hv : v ∉ s) (l : ℝ) (hk : k ≤ -a v) :
    (A.read s a hs hv l hk).mat = ((A.model s a hs).read hv l hk).mat := rfl

variable (hb : A.wide.High b) (g : Covers s a b)

@[reassoc (attr := simp)] lemma embed_incl :
    A.embed s a hs hb g ≫ A.incl s a hs = A.expandAll s hb :=
  byLiteral ((A.model s a hs).embed_incl hb g)

@[reassoc (attr := simp)] lemma embed_exp (v) :
    A.embed s a hs hb g ≫ A.exp s a hs v = A.expand v hb :=
  byLiteral ((A.model s a hs).embed_exp hb g v)

@[reassoc (attr := simp)] lemma embed_read (hv : v ∉ s) (l : ℝ) (hk : k ≤ -a v) :
    A.embed s a hs hb g ≫ A.read s a hs hv l hk =
      (RCat.core T .L).map (A.wide.read v l hb (hk.trans (neg_le_neg (g hv)))) :=
  byLiteral ((A.model s a hs).embed_read hv l hk hb g)

@[reassoc (attr := simp)] lemma expandAll_σπ (v : s) :
    A.expandAll s hb ≫ RCat.σπ _ v = A.expand v hb :=
  RCat.lift_σπ ..

@[reassoc] lemma gen_embed (i) :
    (RCat.core T .L).map ((A.model s a hs).gen i) ≫
      A.embed s a hs ((A.model s a hs).genHigh i) ((A.model s a hs).genCovers i) =
    (A.Γ s a hs).ιCore i :=
  byLiteral ((A.model s a hs).gen_embed i)

lemma embed_ext {D : RCat T .L} {f g : A.Γ s a hs ⟶ D}
    (e : ∀ {b} hb (c : Covers s a b), A.embed s a hs hb c ≫ f = A.embed s a hs hb c ≫ g) :
    f = g :=
  RCat.ιCore_ext fun i => by rw [← A.gen_embed s a hs i,Category.assoc,e,Category.assoc]

@[reassoc] lemma inc_embed {b'} (e : b ≤ b') (g' : Covers s a b') :
    (RCat.core T .L).map (A.wide.inc hb e) ≫ A.embed s a hs (hb.mono e) g' =
      A.embed s a hs hb (g'.trans (.of_le e)) :=
  byLiteral ((A.model s a hs).inc_embed hb e g')

@[reassoc] lemma read_tr (hv : v ∉ s) (l : ℝ) (hk : k ≤ -a v)
    {k' l'} (e : k' ≤ k) (z : l' ≤ l) :
    A.read s a hs hv l hk ≫ (RCat.core T .L).map ((A.band v).tr e z) =
      A.read s a hs hv l' (e.trans hk) :=
  byLiteral ((A.model s a hs).read_tr hv l hk e z)

variable (v)

omit [T.AllObj] [T.AllMap] in
lemma tame_band [T.AllObj] [T.AllMap] (v : V) :
    Band.Coords.Tame T (fun _ : Unit => 0) (fun _ => A.coords.band v) :=
  A.tame_coords.band (.const ..)

def bandIncl (k l : ℤ) : (RCat.core T .L).obj ((A.band v).B k l) ⟶ A.LA v :=
  ((A.tame_band v).incl (Moderate.const _ (k:ℤ)) (Moderate.const _ (l:ℤ))).isRMap_col.toHom

def bandProj (k l : ℤ) : A.LA v ⟶ (RCat.core T .L).obj ((A.band v).B k l) :=
  ((A.tame_band v).proj (Moderate.const _ (k:ℤ)) (Moderate.const _ (l:ℤ))).isRMap_row.toHom

lemma bandIncl_mat (k l) : (A.bandIncl v k l).mat = ((A.coords.band v).incl k l).mat := rfl
lemma bandProj_mat (k l) : (A.bandProj v k l).mat = ((A.coords.band v).proj k l).mat := rfl

@[reassoc (attr := simp)] lemma bandIncl_proj (k l) :
    A.bandIncl v k l ≫ A.bandProj v k l = 𝟙 _ :=
  byLiteral ((A.coords.band v).incl_proj k l)

@[reassoc (attr := simp)] lemma bandProj_incl (k l) :
    A.bandProj v k l ≫ A.bandIncl v k l =
      (A.LA v).mask ((A.LA v).mid k l) :=
  byLiteral ((A.coords.band v).proj_incl k l)

@[reassoc] lemma bandIncl_unit (i) :
    A.bandIncl v i (i+1) = (A.LA v).ιCore i :=
  byLiteral ((A.coords.band v).incl_unit i)

@[reassoc] lemma bandProj_unit (i) :
    A.bandProj v i (i+1) = (A.LA v).πCore i :=
  byLiteral ((A.coords.band v).proj_unit i)

@[reassoc] lemma expand_bandProj {k : ℤ} (hk : (k:ℝ) ≤ -b v) (l : ℤ) :
    A.expand v hb ≫ A.bandProj v k l =
    (RCat.core T .L).map (A.wide.read v l hb hk) :=
  byLiteral (A.coords.expand_proj v hb hk l)

lemma expand_allows {k : ℤ} (hk : (k:ℝ) ≤ -b v) :
    (A.expand v hb).mat.Allows 0 k :=
  A.coords.expand_allows v hb hk

variable {v}

@[reassoc] lemma exp_bandProj (hv : v ∉ s) {k : ℤ} (l : ℤ) (hk : (k:ℝ) ≤ -a v) :
    A.exp s a hs v ≫ A.bandProj v k l = A.read s a hs hv l hk :=
  byLiteral ((A.model s a hs).exp_proj hv l hk)

omit [T.AllObj] [T.AllMap] in
lemma exp_allows [T.AllObj] [T.AllMap] {v : V}
    (hv : v ∉ s) {k : ℤ} (hk : (k:ℝ) ≤ -a v) (j : ℤ) :
    (A.exp s a hs v).mat.Allows j k :=
  (A.model s a hs).exp_allows hv hk j

end Atlantic
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

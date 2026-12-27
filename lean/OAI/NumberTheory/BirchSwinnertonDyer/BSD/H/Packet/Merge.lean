module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Triangle

@[expose] public section
noncomputable section

/-!
Sum records combine packets across complementary sectors or overlapping bands.
We also give the axis-changing operation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {b : Basis K} {g : K →ₐ[ℚ] F} {r : Request}

lemma entropy_with_free (X : Stock F A) {C : Type} {d : Base} (x : A → B) {y : A → C}
    (hy : (X.map y).entropy d = 0)
    (sep : X.values.InjOn (fun a => (x a, y a))) :
    (X.map x).entropy d = X.entropy d := by
  have h := X.entropy_pair x y d
  rw [hy, add_zero, X.entropy_map_eq _ sep] at h
  exact le_antisymm (X.entropy_map_le x d) h

/-- Tagged signal after arbitrary recoding of a revealed vector. -/
lemma tagged_revealed {X : Stock F A} {x : A → B} {e : Axis} {I m}
    (hx : (X.map x).Also e.val) (f : B → 𝓞 K) :
    X.Tagged e g I m (f ∘ x) := by
  have h := hx.map f
  rw [Stock.map_map] at h
  exact Stock.Also.tagged h

lemma cube_add {x y : 𝓞 K} {n m} (hx : InCube b n x) (hy : InCube b m y) :
    InCube b (n+m) (x+y) := by
  intro i
  rw [map_add,Finsupp.add_apply,Nat.cast_add]
  exact ⟨add_nonneg (hx i).1 (hy i).1, add_lt_add (hx i).2 (hy i).2⟩

namespace Possible

private lemma left_recovered {D : Type} [AddGroup D] (X : Stock F (D × D)) {d : Base}
    (hy : (X.map fun a => a.1 + a.2).entropy d = 0) :
    (X.map Prod.fst).entropy d = X.entropy d ∧ (X.map Prod.snd).entropy d = X.entropy d := by
  constructor <;> apply entropy_with_free _ _ hy
  · rintro ⟨x₁,y₁⟩ _ ⟨x₂,y₂⟩ _ he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact Prod.ext rfl (add_left_cancel h)
  · rintro ⟨x₁,y₁⟩ _ ⟨x₂,y₂⟩ _ he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact Prod.ext (add_right_cancel h) rfl

private lemma merge {e T₁ T₂ I J n m p q}
    (hp : Possible b g ⟨⟨e,T₁⟩,⟨I,m⟩,n⟩ p)
    (hq : Possible b g ⟨⟨e,T₂⟩,⟨J,m⟩,n⟩ q)
    {T : Finset Base} (h₁ : T ⊆ T₁) (h₂ : T ⊆ T₂)
    {V : Band} (hI : V.sub I) (hJ : V.sub J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : Quote) (L : Type) (_ : Finite L) (_ : Nonempty L)
      (Y : Stock F ((L → 𝓞 K) × (L → 𝓞 K))),
      Possible b g ⟨⟨e,T⟩,⟨V,m⟩,2*n⟩ z ∧
      Y.Ready e ∧
      Shows b g ⟨⟨e,T₁⟩,⟨I,m⟩,n⟩ Y Prod.fst ∧
      Shows b g ⟨⟨e,T₂⟩,⟨J,m⟩,n⟩ Y Prod.snd ∧
      (Y.map fun a => a.1+a.2).Also e.val ∧
      Y.entropy e.val + size L * z.E = size L * (p.E + q.E) ∧
      Y.height + size L * z.h ≤ size L * (p.h + q.h + ε) := by
  obtain ⟨L,_,_,X,X',hx,hx',hE,hH,hE',hH'⟩ := hp.two hq
  let Z := (X.prod X').promote e
  have c := (X.prod X').continues_promote e
  have sz : Shows b g _ Z Prod.fst :=
    hx.shows.via ((X.continues_prod_left X' e).trans (c.map Prod.fst))
  have sz' : Shows b g _ Z Prod.snd :=
    hx'.shows.via ((X.continues_prod_right X' e).trans (c.map Prod.snd))
  have add : Shows b g ⟨⟨e,T⟩,⟨V,m⟩,2*n⟩ Z (fun a => a.1+a.2) := by
    constructor
    · intro d hd
      apply Z.free_mapped
      apply c.free
      rw [X.entropy_prod, hx.free d (h₁ hd), hx'.free d (h₂ hd), add_zero]
    · intro a ha i
      simpa only [two_mul, Pi.add_apply] using cube_add (sz.cube a ha i) (sz'.cube a ha i)
    · intro i
      exact ((sz.tag i).narrow hI.1 hI.2).add ((sz'.tag i).narrow hJ.1 hJ.2)
  obtain ⟨z,Y,hz,hy,cy,ha,_,he,hh⟩ := add.reveal (Stock.ready_promote _ _) (mul_pos (size_pos L) hε)
  refine ⟨z,L,inferInstance,inferInstance,Y,hz,hy,sz.continues cy,sz'.continues cy,ha,he.trans ?_,hh.trans ?_⟩
  · change ((X.prod X').promote e).entropy e.val = _
    rw [Stock.entropy_promote,X.entropy_prod,← hE,← hE',mul_add,size_mul_E,size_mul_E]
  · rw [mul_add, mul_add]
    refine add_le_add (((X.prod X').height_promote e).trans ((X.height_prod X').trans ?_)) le_rfl
    exact add_le_add ((size_mul_h _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left hH (size_pos L).le))
      ((size_mul_h _ _).symm.trans_le (mul_le_mul_of_nonneg_left hH' (size_pos L).le))

lemma merge_band {S n m I J p q}
    (hp : Possible b g ⟨S,⟨I,m⟩,n⟩ p) (hq : Possible b g ⟨S,⟨J,m⟩,n⟩ q)
    {V U : Band} (hI : V.sub I) (hJ : V.sub J) (ha : I.a ≤ U.a) (hb : U.b ≤ J.b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p' q', Possible b g ⟨S,⟨V,m⟩,2*n⟩ p' ∧ Possible b g ⟨S,⟨U,m⟩,n⟩ q' ∧
      p'.E + q'.E = p.E + q.E ∧ p'.h + q'.h ≤ p.h + q.h + ε := by
  rcases S with ⟨e,T⟩
  obtain ⟨z,L,_,_,Y,hz,_,l,r,sum,he,hh⟩ :=
    merge hp hq le_rfl le_rfl hI hJ hε
  have hu : Shows b g ⟨⟨e,T⟩,⟨U,m⟩,n⟩ Y Prod.fst := by
    refine ⟨l.free,l.cube,fun i => (l.tag i).stitch (b' := J) ?_ ha hb
      (lt_of_le_of_lt hJ.1 (V.lt.trans_le hI.2))⟩
    refine ((tagged_revealed sum (· i)).sub (r.tag i)).congr ?_
    intro a _
    exact add_sub_cancel_right _ _
  obtain ⟨w,hw,hE,hH⟩ := hu.possible
  have recov := (left_recovered Y (Stock.entropy_zero_of_also _ sum)).1
  refine ⟨z,w,hz,hw,mul_left_cancel₀ (size_pos L).ne' ?_,
    (mul_le_mul_iff_right₀ (size_pos L)).mp ?_⟩
  · rw [add_comm,mul_add,hE,recov,he]
  · rw [add_comm,mul_add]
    exact (add_le_add hH le_rfl).trans hh

lemma merge_cut {v q₁ q₂} (hv : v ≠ 0)
    (h₁ : Possible b g (r.cut v) q₁) (h₂ : Possible b g (r.cut (-v)) q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q, Possible b g (r.resize (2*r.side)) q ∧
      q.E = q₁.E + q₂.E ∧ q.h ≤ q₁.h + q₂.h + ε := by
  have sub d : r.sector.dirs ⊆ (r.sector.cut d).dirs :=
    fun _ h => (r.sector.mem_dirs_cut _ _).mpr (.inr h)
  have subI : r.stamp.band.sub r.stamp.band := ⟨le_rfl,le_rfl⟩
  obtain ⟨z,L,_,_,Y,hz,hy,l,r',sum,he,hh⟩ :=
    merge h₁ h₂ (sub v) (sub (-v)) subI subI hε
  have nz : r.sector.axis.val ≠ 0 := fun h => by simpa [h] using r.sector.axis.prop
  have free d : (Y.map fun a => a.1+a.2).entropy d = 0 :=
    Stock.free_opposite _ _ _ nz (Stock.entropy_zero_of_also _ sum)
      (Y.free_mapped hy.entropy_back _)
  have mem d := (r.sector.mem_dirs_cut d d).mpr (.inl rfl)
  have zero := Y.free_opposite v r.sector.axis.val hv
    ((left_recovered Y (free v)).1.symm.trans (l.free v (mem _)))
    ((left_recovered Y (free (-v))).2.symm.trans (r'.free _ (mem _)))
  rw [zero,zero_add] at he
  exact ⟨z,hz,mul_left_cancel₀ (size_pos L).ne' he,
    (mul_le_mul_iff_right₀ (size_pos L)).mp
      ((le_add_of_nonneg_left Y.height_nonneg).trans hh)⟩

lemma cut_listen {X : Stock F A} {d : Base} (h : X.Also d)
    {δ : ℝ} (hδ : 0 < δ) (v : FPlace F) (P : Page) (x : A → 𝓞 K) (U : Cell) :
    (X.alg v).twistProj P U ((X.mic v).readK x) =
    (X.alg v).twistProj P (Cell.cut (Base.plane d) δ ⊓ U) ((X.mic v).readK x) := by
  rw [← (X.alg v).twistProj_cut_add P ((X.alg v).twistProj P U _) (Base.plane d) hδ.ne',
    BandAlg.twistProj_proj,BandAlg.twistProj_proj]
  refine add_eq_left.mpr ((h.page P).zero_readK hδ (fun q hq => ?_) x)
  have := (Cell.mem_cut (neg_ne_zero.mpr hδ.ne')).mp hq.1
  rw [inner_neg_left,neg_lt_neg_iff] at this
  exact this.le

lemma tag_turn {X : Stock F A} {x : A → 𝓞 K} {e f : Axis} {I J : Band} {m}
    (h : X.Tagged e g I m x)
    {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (h₁ : X.Also (l • f.val - e.val))
    (h₂ : X.Also (e.val - u • f.val))
    (ha : I.a ≤ l * J.a) (hb : u * J.b ≤ I.b) :
    X.Tagged f g J m x := by
  intro v P V hV
  have up := hl.trans_le hu
  obtain ⟨α,α₁,α₂⟩ := exists_between (ha.trans_lt (mul_lt_mul_of_pos_left hV.1 hl))
  obtain ⟨β,β₁,β₂⟩ := exists_between ((mul_lt_mul_of_pos_left hV.2 up).trans_le hb)
  have ord := (mul_lt_mul_of_pos_left V.lt hl).trans_le
    (mul_le_mul_of_nonneg_right hu V.pos_b.le)
  let R : Band := ⟨α,β,I.pos.trans α₁,α₂.trans (ord.trans β₁)⟩
  rw [cut_listen h₁ (sub_pos.mpr α₂), cut_listen h₂ (sub_pos.mpr β₁)]
  refine (h v P R ⟨α₁,β₂⟩).refine_cell (fun q hq => ?_)
  have ha := (Cell.mem_cut (sub_pos.mpr α₂).ne').mp hq.2.1
  have hb := (Cell.mem_cut (sub_pos.mpr β₁).ne').mp hq.1
  simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,← horizontal_apply] at ha hb
  obtain ⟨va,vb⟩ := Band.mem_cell.mp hq.2.2
  apply Band.mem_cell.mpr
  constructor
  · change α < _
    linarith only [ha, mul_lt_mul_of_pos_left va hl]
  · change _ < β
    linarith only [hb, mul_lt_mul_of_pos_left vb up]

lemma turn {S n m I q} (hq : Possible b g ⟨S,⟨I,m⟩,n⟩ q)
    {T : Sector} (ht : T.dirs ⊆ S.dirs) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (h₁ : l • T.axis.val - S.axis.val ∈ S.dirs)
    (h₂ : S.axis.val - u • T.axis.val ∈ S.dirs)
    {J : Band} (ha : I.a ≤ l * J.a) (hb : u * J.b ≤ I.b) :
    ∃ p, Possible b g ⟨T,⟨J,m⟩,n⟩ p ∧ q.E ≤ u * p.E ∧ p.h ≤ q.h := by
  obtain ⟨Y,hY,rfl⟩ := hq
  obtain ⟨X,hx,hE,hH,both⟩ := hY.enforce
  have show' : Fits b g ⟨T,⟨J,m⟩,n⟩ (X.promote T.axis) :=
    fits_promote (fun d hd => hx.free d (ht hd)) hx.cube
      (fun i => tag_turn (hx.tagged i) hl hu (both _ h₁) (both _ h₂) ha hb)
  refine ⟨_,show'.possible,?_,le_trans
    (div_le_div_of_nonneg_right (X.height_promote _) (size_pos _).le) hH⟩
  rw [← hE]
  dsimp only [val]
  rw [X.entropy_promote,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (size_pos _).le
  have k := X.entropy_add (S.axis.val - u • T.axis.val) (u • T.axis.val)
  rwa [sub_add_cancel,hx.free _ h₂,zero_add,X.entropy_smul (hl.le.trans hu)] at k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Possible

module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Horn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

structure Green {L : Type*} [Lattice L] [BoundedOrder L] (a a' b b' c : L) : Prop where
  left : IsCompl a a'
  right : IsCompl b b'
  ports : Ports a b b'
  horn : a ⊓ b ≤ c

theorem green {L : Type*} [Lattice L] [BoundedOrder L] {a a' c : L}
    (h : IsCompl a a') (k : a ≤ c) : Green a a' a a' c :=
  ⟨h,h,by simp [Ports], by simpa⟩

abbrev Go (p : G.R) (a a' b b' c : E.Cut) :=
  Green (wall p a) (wall p a') (wall p b) (wall p b') (wall p c)

/-- Through-tier logic transfer, with length budget L. -/
structure Cable (E : Lab C) (p : G.R) (D : Lab C') (q : H.R) (L : ℝˢ) where
  aligned : p.val ≼ₐ[q.val] 1 ∧ q.val ≼ₐ[p.val] 1
  link : E.Cut → D.Cut → Prop
  top : link ⊤ ⊤
  bot : link ⊥ ⊥
  budget : 0 ≤ L ∧ L ≼ₐ[p.val] 1
  len {a u} : link a u → u.dim.val ≤ₐ[p.val] L * a.dim.val
  go : ∀ {a a' b b' c u u' v v' w}, link a u → link a' u' → link b v → link b' v' →
    link c w → Go p a a' b b' c → Go q u u' v v' w

namespace Cable

variable {L : ℝˢ} {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

theorem complementary {a a'} {u u'} (x : P.link a u) (y : P.link a' u')
    (h : IsCompl (wall p a) (wall p a')) :
    IsCompl (wall q u) (wall q u') :=
  (P.go x y x y x (green h le_rfl)).left

theorem mono {a a' c} {u u' w} (x : P.link a u) (y : P.link a' u') (z : P.link c w)
    (h : IsCompl (wall p a) (wall p a')) (le : wall p a ≤ wall p c) :
    wall q u ≤ wall q w := by
  simpa using (P.go x y x y z (green h le)).horn

theorem congr {a a' c} {u u' w} (x : P.link a u) (y : P.link a' u') (z : P.link c w)
    (h : IsCompl (wall p a) (wall p a')) (e : wall p a = wall p c) :
    wall q u = wall q w :=
  le_antisymm (mono x y z h e.le) (mono z y x (e ▸ h) e.ge)

/-- Ray transport (bits linked). -/
structure Wire (P : Cable E p D q L) (X : E.Ray) (U : D.Ray) : Prop where
  src : X.Whole p
  dst : U.Whole q
  cut (i : ℤˢ) : P.link (X.cut i) (U.cut i)

/-- Wave transport. -/
structure Twin (P : Cable E p D q L) (F : Bay E p) (X X' : E.Ray) (U U' : D.Ray) : Prop where
  wave : F.Wave X X'
  fst : P.Wire X U
  snd : P.Wire X' U'

namespace Twin

theorem symm (x : P.Twin F X X' U U') : P.Twin F X' X U' U :=
  ⟨x.wave.symm,x.snd,x.fst⟩

/-- Equality transport: the asymmetric version,
to allow establishing covariance. -/
theorem eq (x : P.Twin F X X' U U') (y : P.Wire Y V) (e : X ≈ᵣ[p] Y) : U ≈ᵣ[q] V :=
  Ray.near_of_high x.fst.dst y.dst (fun i =>
    congr (x.fst.cut i) (x.snd.cut _) (y.cut i) (x.wave.compl i)
      (e.high x.fst.src.integral y.src.integral i))

theorem compl (x : P.Twin F X X' U U') : Ray.OppBits q U U' :=
  fun i => complementary (x.fst.cut i) (x.snd.cut _) (x.wave.compl i)

theorem green (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V')
    {c w} (z : P.link c w) (i j : ℤˢ) (le : X.high p i ⊓ Y.high p j ≤ wall p c) :
    Green (U.high q i) (U'.high q (1-i)) (V.high q j) (V'.high q (1-j)) (wall q w) :=
  P.go (x.fst.cut i) (x.snd.cut _) (y.fst.cut j) (y.snd.cut _) z
    ⟨x.wave.compl i,y.wave.compl j,x.wave.split y.wave i j,le⟩

theorem split (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V') :
    Ray.SplitBits q U V V' :=
  fun i j => (x.green y (x.fst.cut i) i j inf_le_left).ports

theorem horn (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V') (z : P.Wire Z W)
    (h : Ray.Horn p X Y Z) : Ray.Horn q U V W :=
  fun i j => (x.green y (z.cut _) i j (h i j)).horn

end Twin

/-- Induced calibrated system on transported waves. -/
def bay (P : Cable E p D q L) (F : Bay E p) : Bay D q where
  seed U U' := ∃ X X', P.Twin F X X' U U'
  symm := by rintro _ _ ⟨_,_,h⟩; exact ⟨_,_,h.symm⟩
  mild := by rintro _ _ ⟨_,_,h⟩; exact h.fst.dst.mild
  splits := by
    rintro _ _ _ _ ⟨_,_,x⟩ ⟨_,_,y⟩
    exact Ray.split_of_bits y.compl (x.split y) y.fst.dst y.snd.dst x.fst.dst

theorem Twin.out (x : P.Twin F X X' U U') : (P.bay F).Wave U U' :=
  ⟨(P.bay F).beam ⟨_,_,x⟩,x.fst.dst,x.snd.dst⟩

theorem Twin.add (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V')
    (z : P.Twin F Z Z' W W') (e : X + Y ≈ᵣ[p] Z) :
    U + V ≈ᵣ[q] W := by
  obtain ⟨h,k⟩ := (x.wave.add_iff y.wave z.wave).mp e
  exact (x.out.add_iff y.out z.out).mpr ⟨x.horn y z.fst h,x.symm.horn y.symm z.snd k⟩

theorem _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_zero (t : ℝˢ) :
    (0:E.Ray).cut t = if t ≤ 0 then ⊤ else ⊥ := by
  ext w
  split_ifs <;> simp_all only [labEval,Flag.cut_zero,↓reduceIte]

theorem Wire.zero : P.Wire 0 0 :=
  ⟨.zero,.zero,fun i => by
    rw [Ray.cut_zero,Ray.cut_zero]; split; exact P.top; exact P.bot⟩

theorem Twin.zero : P.Twin F 0 0 0 0 := ⟨.zero,.zero,.zero⟩

/-- Common radius exists. -/
theorem Wire.box (x : P.Wire X U) :
    ∃ r : ℤˢ, 0 ≤ r ∧ (r:ℝˢ) ≼ₐ[p.val] 1 ∧ X.ZBox r ∧ U.ZBox r := by
  obtain ⟨r,n,m,a⟩ := x.src
  obtain ⟨s,l,k,b⟩ := x.dst
  rcases le_total r s with h|h
  · exact ⟨s,l,by trop [P.aligned],a.mono h,b⟩
  · exact ⟨r,n,m,a,b.mono h⟩

end Cable

theorem Curve.threshold (f : Curve G) {r : ℤˢ} (n : 0 ≤ r) (m : G.Mod r) (t : ℝˢ) :
    ∃ j : ℤˢ, ∀ i : ℤˢ, -r ≤ i → i ≤ r → (t ≤ f i ↔ j ≤ i) := by
  let I := ZSeg (-r) r
  have : G.Small I := ZSeg.small _ _ (by push_cast; trop) m
  have : Nonempty I := ⟨ZSeg.mk r ((neg_nonpos.mpr n).trans n) le_rfl⟩
  let g (i : I) := if t ≤ f (ZSeg.val i) then ZSeg.val i else r+1
  have : ∃ a, ∀ i, g a ≤ g i := by
    obtain ⟨u,e⟩ := (show Legal g by unfold g; legal).internal
    rw [e]
    have fin : HFinite I := inferInstance
    have ne : Nonempty I := inferInstance
    standardize with fin ne
    exact Finite.exists_min _
  obtain ⟨a,h⟩ := this
  refine ⟨g a,fun i l u => ⟨fun k => ?_, fun k => ?_⟩⟩
  · refine (h (ZSeg.mk i l u)).trans ?_
    unfold g; simp [k]
  · unfold g at k; split at k
    · exact le_trans (by assumption) (f.mono (show (ZSeg.val a : ℝˢ) ≤ i by exact_mod_cast k))
    · xrtrop +cash

theorem Ray.bend_cut {f : Curve G} {r : ℤˢ} {X : E.Ray} (x : X.ZBox r) {t : ℝˢ} {j : ℤˢ}
    (e : ∀ i : ℤˢ, -r ≤ i → i ≤ r → (t ≤ f i ↔ j ≤ i)) :
    (X.bend f).cut t = X.cut j := by
  ext1; funext w; dsimp only [labEval]
  stage (X w) (X w) [x w]
  rintro z _ _ _ ⟨h,a,b⟩
  rw [← h,e, hintCast_le]
  · rw [← h] at a; exact_mod_cast a
  · rw [← h] at b; exact_mod_cast b

theorem Ray.bend_cuts {X : E.Ray} (x : X.Whole p) (f : Curve G) (t : ℝˢ) :
    ∃ j : ℤˢ, (X.bend f).cut t = X.cut j := by
  obtain ⟨r,n,m,z⟩ := x
  obtain ⟨j,e⟩ := f.threshold n (by rtrop) t
  exact ⟨j,bend_cut z e⟩

namespace Cable

variable {L : ℝˢ} {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

variable {f : Curve G} {g : Curve H}

theorem Wire.link_bend (x : P.Wire X U) (eq : f.run = g.run) (t : ℝˢ) :
    P.link ((X.bend f).cut t) ((U.bend g).cut t) := by
  obtain ⟨r,n,m,a,b⟩ := x.box
  obtain ⟨j,e⟩ := f.threshold n (by rtrop) t
  rw [Ray.bend_cut a e]
  rw [eq] at e
  rw [Ray.bend_cut b e]
  exact x.cut _

theorem match_tame (P : Cable E p D q L) (eq : f.run = g.run) (t : f.Tame p) : g.Tame q := by
  intro x h
  rw [← eq]
  have a := P.aligned
  trop only [a,t (x:=x) (by trop)]

/-- Can transport common bends because the cuts simply reindex. -/
theorem Wire.bend (x : P.Wire X U) (eq : f.run = g.run) (t : f.Tame p) (w : f.Whole) :
    P.Wire (X.bend f) (U.bend g) :=
  ⟨x.src.bend t w,x.dst.bend (P.match_tame eq t) (by intro; rw [← eq]; exact w _),
    fun _ => x.link_bend eq _⟩

theorem Twin.bend (x : P.Twin F X X' U U') (eq : f.run = g.run) (t : f.Tame p) (w : f.Whole) :
    P.Twin F (X.bend f) (X'.bend f.flip) (U.bend g) (U'.bend g.flip) :=
  ⟨x.wave.bend t w,x.fst.bend eq t w,x.snd.bend (by funext; simp only [Curve.flip_run,eq]) t.flip w.flip⟩

end Cable
end OAI.NumberTheory.RankCircuits.XTR.Lab
